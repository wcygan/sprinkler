import Aeneas
import SprinklerCore

/-!
# Verified RX Kernel-Timestamp, Clock-Step & Attribution Proofs
(against Aeneas-extracted `sprinkler_core::rx_classify`)

Proves panic-freedom, checked & saturating queue-delay bounds, 3-way checked kernel-gap
partitioning (`Valid`, `BackwardStep`, `Unavailable`), wall-clock & combined RX clock-step
detection, monotonic socket-drop delta accounting, complete 6-variant precedence/exhaustiveness
of `classify_rx_event`, and end-to-end soundness/liveness properties of `evaluate_rx_packet`
directly on the Rust MIR extracted from `crates/sprinkler-core/src/rx_classify.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.RxClassify

private lemma u64_saturating_sub_val (a b : Std.U64) :
    (UScalar.saturating_sub a b).val = a.val - b.val := by
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
  have ha : a.bv.toNat < 18446744073709551616 := a.bv.isLt
  rw [h2]
  exact Nat.mod_eq_of_lt (by omega)

private lemma u64_saturating_add_ge_left (a b : Std.U64) :
    (UScalar.saturating_add a b).val ≥ a.val := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max]
  have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
  have ha : a.bv.toNat < 18446744073709551616 := a.bv.isLt
  rw [h2]
  have hmin : min (18446744073709551616 - 1) (a.bv.toNat + b.bv.toNat) < 18446744073709551616 := by
    omega
  rw [Nat.mod_eq_of_lt hmin]
  exact le_min (by omega) (Nat.le_add_right _ _)

/-- `rx_queue_delay_ns` never panics, is bounded above by `userspace_rx_ns`, saturates to `0`
    on backward clock steps (`userspace_rx_ns ≤ kernel_rx_ns`), and equals the exact difference
    `userspace_rx_ns - kernel_rx_ns` otherwise. -/
theorem rx_queue_delay_ns_spec (kernel_rx_ns userspace_rx_ns : Std.U64) :
    rx_classify.rx_queue_delay_ns kernel_rx_ns userspace_rx_ns ⦃ delay =>
      delay.val ≤ userspace_rx_ns.val ∧
      (userspace_rx_ns.val ≤ kernel_rx_ns.val → delay = 0#u64) ∧
      (kernel_rx_ns.val ≤ userspace_rx_ns.val → delay.val = userspace_rx_ns.val - kernel_rx_ns.val) ⦄ := by
  unfold rx_classify.rx_queue_delay_ns
  simp only [core.num.U64.saturating_sub]
  have hval := u64_saturating_sub_val userspace_rx_ns kernel_rx_ns
  step*
  refine ⟨by omega, ?_, fun _ => hval⟩
  intro hle
  apply UScalar.eq_of_val_eq
  have h0 : (0#u64).val = 0 := rfl
  omega

/-- `checked_rx_queue_delay_ns` never panics, returns `some d` with
    `d.val = userspace_rx_ns.val - kernel_rx_ns.val` iff `kernel_rx_ns.val ≤ userspace_rx_ns.val`,
    and returns `none` iff `userspace_rx_ns.val < kernel_rx_ns.val`. -/
@[step]
theorem checked_rx_queue_delay_ns_spec (kernel_rx_ns userspace_rx_ns : Std.U64) :
    rx_classify.checked_rx_queue_delay_ns kernel_rx_ns userspace_rx_ns ⦃ res =>
      ((∃ d, res = some d ∧ d.val = userspace_rx_ns.val - kernel_rx_ns.val) ↔
        kernel_rx_ns.val ≤ userspace_rx_ns.val) ∧
      (∀ d, res = some d →
        kernel_rx_ns.val ≤ userspace_rx_ns.val ∧ d.val = userspace_rx_ns.val - kernel_rx_ns.val) ∧
      (res = none ↔ userspace_rx_ns.val < kernel_rx_ns.val) ⦄ := by
  unfold rx_classify.checked_rx_queue_delay_ns
  by_cases hge : userspace_rx_ns >= kernel_rx_ns
  · simp only [hge, ↓reduceIte]
    have hle : kernel_rx_ns.val ≤ userspace_rx_ns.val := by scalar_tac
    step as ⟨d, hd⟩
    refine ⟨⟨fun _ => hle, fun _ => ⟨d, rfl, by omega⟩⟩, ?_, ?_⟩
    · intro d' hd'
      injection hd' with h
      subst h
      exact ⟨hle, by omega⟩
    · simp only [reduceCtorEq, false_iff]
      omega
  · simp only [hge, ↓reduceIte]
    step*

/-- `checked_kernel_rx_gap_ns` never panics and yields an exact 3-way partition:
    - `Valid d` with `d.val = cur.val - prev.val` iff both timestamps are `some` and `prev ≤ cur`,
    - `BackwardStep` iff both timestamps are `some` and `cur < prev`,
    - `Unavailable` iff either timestamp is `none`. -/
@[step]
theorem checked_kernel_rx_gap_ns_spec
    (prev_kernel_rx_ns cur_kernel_rx_ns : Option Std.U64) :
    rx_classify.checked_kernel_rx_gap_ns prev_kernel_rx_ns cur_kernel_rx_ns ⦃ gap =>
      ((∃ d, gap = .Valid d) ↔
        ∃ prev cur, prev_kernel_rx_ns = some prev ∧ cur_kernel_rx_ns = some cur ∧
          prev.val ≤ cur.val) ∧
      (∀ d, gap = .Valid d ↔
        ∃ prev cur, prev_kernel_rx_ns = some prev ∧ cur_kernel_rx_ns = some cur ∧
          prev.val ≤ cur.val ∧ d.val = cur.val - prev.val) ∧
      (gap = .BackwardStep ↔
        ∃ prev cur, prev_kernel_rx_ns = some prev ∧ cur_kernel_rx_ns = some cur ∧
          cur.val < prev.val) ∧
      (gap = .Unavailable ↔
        prev_kernel_rx_ns = none ∨ cur_kernel_rx_ns = none) ⦄ := by
  unfold rx_classify.checked_kernel_rx_gap_ns
  cases prev_kernel_rx_ns with
  | none =>
    step*
  | some prev =>
    cases cur_kernel_rx_ns with
    | none =>
      step*
    | some cur =>
      by_cases hge : cur >= prev
      · simp only [hge, ↓reduceIte]
        have hle : prev.val ≤ cur.val := by scalar_tac
        step as ⟨d, hd⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact ⟨fun _ => ⟨prev, cur, rfl, rfl, hle⟩, fun _ => ⟨d, rfl⟩⟩
        · intro d'
          constructor
          · intro h
            injection h with h
            subst h
            exact ⟨prev, cur, rfl, rfl, hle, by omega⟩
          · rintro ⟨p, c, hp, hc, _, hval⟩
            injection hp with hp
            injection hc with hc
            subst hp
            subst hc
            congr 1
            apply UScalar.eq_of_val_eq
            omega
        · simp only [reduceCtorEq, false_iff, Option.some.injEq, not_exists, not_and]
          intro p c hp hc
          subst hp
          subst hc
          omega
        · simp
      · simp only [hge, ↓reduceIte]
        have hlt : cur.val < prev.val := by scalar_tac
        step*
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [reduceCtorEq, exists_false, false_iff, Option.some.injEq, not_exists, not_and]
          intro p c hp hc
          subst hp
          subst hc
          omega
        · intro d'
          simp only [reduceCtorEq, false_iff, Option.some.injEq, not_exists, not_and]
          intro p c hp hc hle'
          subst hp
          subst hc
          omega
        · exact ⟨fun _ => ⟨prev, cur, rfl, rfl, hlt⟩, fun _ => trivial⟩
        · simp

/-- `valid_kernel_gap` never panics, returns `some g` iff `gap = .Valid g`,
    and returns `none` iff `gap` is `.BackwardStep` or `.Unavailable`. -/
@[step]
theorem valid_kernel_gap_spec (gap : rx_classify.KernelGap) :
    rx_classify.valid_kernel_gap gap ⦃ res =>
      (∀ g, res = some g ↔ gap = .Valid g) ∧
      (res = none ↔ gap = .BackwardStep ∨ gap = .Unavailable) ⦄ := by
  unfold rx_classify.valid_kernel_gap
  cases gap <;> step*

/-- `is_wall_clock_step` never panics and returns `true` iff `prev_userspace_rx_ns = some prev`
    and either `cur_userspace_rx_ns < prev` (backward userspace step) or `tolerance_ns > 0`
    with `mono_gap_ns = some mono` and `|(cur_userspace_rx_ns - prev) - mono| > tolerance_ns`. -/
@[step]
theorem is_wall_clock_step_spec
    (prev_userspace_rx_ns : Option Std.U64)
    (cur_userspace_rx_ns : Std.U64)
    (mono_gap_ns : Option Std.U64)
    (tolerance_ns : Std.U64) :
    rx_classify.is_wall_clock_step prev_userspace_rx_ns cur_userspace_rx_ns
      mono_gap_ns tolerance_ns ⦃ is_step =>
      is_step = true ↔
        ∃ prev, prev_userspace_rx_ns = some prev ∧
          (cur_userspace_rx_ns.val < prev.val ∨
            (prev.val ≤ cur_userspace_rx_ns.val ∧
             tolerance_ns.val > 0 ∧
             ∃ mono, mono_gap_ns = some mono ∧
               let wall_gap := cur_userspace_rx_ns.val - prev.val
               (if wall_gap ≥ mono.val then wall_gap - mono.val else mono.val - wall_gap) >
                 tolerance_ns.val)) ⦄ := by
  unfold rx_classify.is_wall_clock_step
  cases prev_userspace_rx_ns with
  | none =>
    step*
  | some p =>
    by_cases hlt : cur_userspace_rx_ns < p
    · simp only [hlt, ↓reduceIte]
      step*
    · simp only [hlt, ↓reduceIte]
      have hle : p.val ≤ cur_userspace_rx_ns.val := by scalar_tac
      by_cases htol : tolerance_ns = 0#u64
      · simp only [htol, ↓reduceIte]
        step*
      · simp only [htol, ↓reduceIte]
        have htol_pos : tolerance_ns.val > 0 := by scalar_tac
        cases mono_gap_ns with
        | none =>
          step*
        | some mono =>
          step as ⟨wall_gap, hwg⟩
          by_cases hwm : wall_gap >= mono
          · simp only [hwm, ↓reduceIte]
            have hwm' : wall_gap.val ≥ mono.val := by scalar_tac
            step as ⟨diff, hdiff⟩
            have hwg_val : wall_gap.val = cur_userspace_rx_ns.val - p.val := by omega
            have hwm_nat : cur_userspace_rx_ns.val - p.val ≥ mono.val := by omega
            constructor
            · intro hgt
              have hgt' : diff.val > tolerance_ns.val := by scalar_tac
              refine ⟨p, rfl, Or.inr ⟨hle, htol_pos, mono, rfl, ?_⟩⟩
              simp only [hwm_nat, ↓reduceIte]
              omega
            · rintro ⟨prev, hp, hdisj⟩
              injection hp with hp
              subst hp
              rcases hdisj with hlt' | ⟨_, _, m, hm, hdiv⟩
              · omega
              · injection hm with hm
                subst hm
                simp only [hwm_nat, ↓reduceIte] at hdiv
                have hgt' : diff.val > tolerance_ns.val := by omega
                scalar_tac
          · simp only [hwm, ↓reduceIte]
            have hwm' : wall_gap.val < mono.val := by scalar_tac
            step as ⟨diff, hdiff⟩
            have hwg_val : wall_gap.val = cur_userspace_rx_ns.val - p.val := by omega
            have hwm_nat : ¬(cur_userspace_rx_ns.val - p.val ≥ mono.val) := by omega
            constructor
            · intro hgt
              have hgt' : diff.val > tolerance_ns.val := by scalar_tac
              refine ⟨p, rfl, Or.inr ⟨hle, htol_pos, mono, rfl, ?_⟩⟩
              simp only [hwm_nat, ↓reduceIte]
              omega
            · rintro ⟨prev, hp, hdisj⟩
              injection hp with hp
              subst hp
              rcases hdisj with hlt' | ⟨_, _, m, hm, hdiv⟩
              · omega
              · injection hm with hm
                subst hm
                simp only [hwm_nat, ↓reduceIte] at hdiv
                have hgt' : diff.val > tolerance_ns.val := by omega
                scalar_tac

/-- `detect_rx_clock_step` never panics and returns `true` iff any of the three clock-step
    triggers holds:
    1. `kernel_gap = .BackwardStep`,
    2. backward dequeue (`∃ k, kernel_rx_ns = some k ∧ userspace_rx_ns.val < k.val`), or
    3. wall-clock step per `is_wall_clock_step`. -/
@[step]
theorem detect_rx_clock_step_spec
    (kernel_gap : rx_classify.KernelGap)
    (kernel_rx_ns : Option Std.U64)
    (userspace_rx_ns : Std.U64)
    (prev_userspace_rx_ns : Option Std.U64)
    (mono_gap_ns : Option Std.U64)
    (tolerance_ns : Std.U64) :
    rx_classify.detect_rx_clock_step kernel_gap kernel_rx_ns userspace_rx_ns
      prev_userspace_rx_ns mono_gap_ns tolerance_ns ⦃ is_step =>
      is_step = true ↔
        kernel_gap = .BackwardStep ∨
        (∃ k, kernel_rx_ns = some k ∧ userspace_rx_ns.val < k.val) ∨
        (∃ prev, prev_userspace_rx_ns = some prev ∧
          (userspace_rx_ns.val < prev.val ∨
            (prev.val ≤ userspace_rx_ns.val ∧
             tolerance_ns.val > 0 ∧
             ∃ mono, mono_gap_ns = some mono ∧
               let wall_gap := userspace_rx_ns.val - prev.val
               (if wall_gap ≥ mono.val then wall_gap - mono.val else mono.val - wall_gap) >
                 tolerance_ns.val))) ⦄ := by
  unfold rx_classify.detect_rx_clock_step
  cases kernel_gap with
  | BackwardStep =>
    step*
  | Valid _ =>
    cases kernel_rx_ns with
    | none =>
      step as ⟨w, hw⟩
      simp [hw]
    | some k =>
      by_cases hlt : userspace_rx_ns < k
      · simp only [hlt, ↓reduceIte]
        step*
      · simp only [hlt, ↓reduceIte]
        have hle : k.val ≤ userspace_rx_ns.val := by scalar_tac
        step as ⟨w, hw⟩
        have hno_deq : ¬(userspace_rx_ns.val < k.val) := by omega
        simp [hw, hno_deq]
  | Unavailable =>
    cases kernel_rx_ns with
    | none =>
      step as ⟨w, hw⟩
      simp [hw]
    | some k =>
      by_cases hlt : userspace_rx_ns < k
      · simp only [hlt, ↓reduceIte]
        step*
      · simp only [hlt, ↓reduceIte]
        have hle : k.val ≤ userspace_rx_ns.val := by scalar_tac
        step as ⟨w, hw⟩
        have hno_deq : ¬(userspace_rx_ns.val < k.val) := by omega
        simp [hw, hno_deq]

/-- `RxDropTracker.observe` never panics, preserves monotonicity of both `last_raw_drops`
    and `total_drops`, leaves state unchanged with `delta = 0` on non-increasing readings,
    and advances `last_raw_drops` and `total_drops` by the exact delta on increases. -/
theorem rx_drop_tracker_observe_spec (st : rx_classify.RxDropTracker) (raw_drops : Std.U64) :
    rx_classify.RxDropTracker.observe st raw_drops ⦃ (delta, st') =>
      st'.last_raw_drops.val ≥ st.last_raw_drops.val ∧
      st'.total_drops.val ≥ st.total_drops.val ∧
      (raw_drops.val ≤ st.last_raw_drops.val → delta = 0#u64 ∧ st' = st) ∧
      (raw_drops.val > st.last_raw_drops.val →
        delta.val = raw_drops.val - st.last_raw_drops.val ∧
        st'.last_raw_drops = raw_drops ∧
        st'.total_drops = st.total_drops.saturating_add delta) ⦄ := by
  unfold rx_classify.RxDropTracker.observe
  simp only [core.num.U64.saturating_sub, core.num.U64.saturating_add, lift]
  have hsub_val := u64_saturating_sub_val raw_drops st.last_raw_drops
  by_cases hgt : raw_drops > st.last_raw_drops
  · simp only [hgt, ↓reduceIte]
    have hadd_ge := u64_saturating_add_ge_left st.total_drops (UScalar.saturating_sub raw_drops st.last_raw_drops)
    step*
  · simp only [hgt, ↓reduceIte]
    step*
    have hle : raw_drops.val ≤ st.last_raw_drops.val := by scalar_tac
    refine ⟨by omega, by omega, ?_, fun h => by omega⟩
    intro _
    apply UScalar.eq_of_val_eq
    have h0 : (0#u64).val = 0 := rfl
    omega

/-- Complete 6-variant precedence and exhaustiveness specification for `classify_rx_event`:
    never panics, and enforces the strict priority order
    `RxSocketDrop > WireLoss > ClockStep > VmReadDelay > WireBurst > OnTime`. -/
@[step]
theorem classify_rx_event_precedence
    (kernel_rx_gap_ns : Option Std.U64)
    (queue_delay_ns socket_drop_delta missing_seq_count burst_gap_threshold_ns vm_delay_threshold_ns : Std.U64)
    (clock_step : Bool) :
    rx_classify.classify_rx_event kernel_rx_gap_ns queue_delay_ns socket_drop_delta
      missing_seq_count burst_gap_threshold_ns vm_delay_threshold_ns clock_step ⦃ attr =>
      (attr = .RxSocketDrop ↔ socket_drop_delta.val > 0) ∧
      (attr = .WireLoss ↔ socket_drop_delta.val = 0 ∧ missing_seq_count.val > 0) ∧
      (attr = .ClockStep ↔
        socket_drop_delta.val = 0 ∧
        missing_seq_count.val = 0 ∧
        clock_step = true) ∧
      (attr = .VmReadDelay ↔
        socket_drop_delta.val = 0 ∧
        missing_seq_count.val = 0 ∧
        clock_step = false ∧
        vm_delay_threshold_ns.val > 0 ∧
        queue_delay_ns.val ≥ vm_delay_threshold_ns.val) ∧
      (attr = .WireBurst ↔
        socket_drop_delta.val = 0 ∧
        missing_seq_count.val = 0 ∧
        clock_step = false ∧
        ¬(vm_delay_threshold_ns.val > 0 ∧ queue_delay_ns.val ≥ vm_delay_threshold_ns.val) ∧
        (∃ k, kernel_rx_gap_ns = some k ∧ k.val < burst_gap_threshold_ns.val)) ∧
      (attr = .OnTime ↔
        socket_drop_delta.val = 0 ∧
        missing_seq_count.val = 0 ∧
        clock_step = false ∧
        ¬(vm_delay_threshold_ns.val > 0 ∧ queue_delay_ns.val ≥ vm_delay_threshold_ns.val) ∧
        (∀ k, kernel_rx_gap_ns = some k → k.val ≥ burst_gap_threshold_ns.val)) ⦄ := by
  unfold rx_classify.classify_rx_event
  by_cases hdrop : socket_drop_delta > 0#u64
  · simp only [hdrop, ↓reduceIte]
    step*
    have hd : socket_drop_delta.val > 0 := by scalar_tac
    have hne : socket_drop_delta.val ≠ 0 := by omega
    simp [hd, hne]
  · simp only [hdrop, ↓reduceIte]
    have hd0 : socket_drop_delta.val = 0 := by scalar_tac
    by_cases hmiss : missing_seq_count > 0#u64
    · simp only [hmiss, ↓reduceIte]
      step*
      have hm : missing_seq_count.val > 0 := by scalar_tac
      have hne : missing_seq_count.val ≠ 0 := by omega
      simp [hd0, hm, hne]
    · simp only [hmiss, ↓reduceIte]
      have hm0 : missing_seq_count.val = 0 := by scalar_tac
      cases clock_step with
      | true =>
        simp only [↓reduceIte]
        step*
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hvm : vm_delay_threshold_ns > 0#u64
        · simp only [hvm, ↓reduceIte]
          have hv : vm_delay_threshold_ns.val > 0 := by scalar_tac
          by_cases hqd : queue_delay_ns ≥ vm_delay_threshold_ns
          · simp only [hqd, ↓reduceIte]
            step*
          · simp only [hqd, ↓reduceIte]
            have hq : ¬(queue_delay_ns.val ≥ vm_delay_threshold_ns.val) := by scalar_tac
            cases kernel_rx_gap_ns with
            | none =>
              step*
            | some k =>
              by_cases hk : k < burst_gap_threshold_ns
              · simp only [hk, ↓reduceIte]
                step*
                have hk' : k.val < burst_gap_threshold_ns.val := by scalar_tac
                have hnk : ¬(k.val ≥ burst_gap_threshold_ns.val) := by omega
                simp [hd0, hm0, hq, hk', hnk]
              · simp only [hk, ↓reduceIte]
                step*
                have hk' : k.val ≥ burst_gap_threshold_ns.val := by scalar_tac
                have hnk : ¬(k.val < burst_gap_threshold_ns.val) := by omega
                simp [hd0, hm0, hq, hk', hnk]
        · simp only [hvm, ↓reduceIte]
          have hv0 : ¬(vm_delay_threshold_ns.val > 0) := by scalar_tac
          cases kernel_rx_gap_ns with
          | none =>
            step*
          | some k =>
            by_cases hk : k < burst_gap_threshold_ns
            · simp only [hk, ↓reduceIte]
              step*
              have hk' : k.val < burst_gap_threshold_ns.val := by scalar_tac
              have hnk : ¬(k.val ≥ burst_gap_threshold_ns.val) := by omega
              simp [hd0, hm0, hv0, hk', hnk]
            · simp only [hk, ↓reduceIte]
              step*
              have hk' : k.val ≥ burst_gap_threshold_ns.val := by scalar_tac
              have hnk : ¬(k.val < burst_gap_threshold_ns.val) := by omega
              simp [hd0, hm0, hv0, hk', hnk]

/-- `evaluate_rx_packet` never panics for any combination of timestamps, gaps, counters,
    or thresholds. -/
theorem evaluate_rx_packet_never_panics
    (prev_kernel_rx_ns cur_kernel_rx_ns prev_userspace_rx_ns : Option Std.U64)
    (userspace_rx_ns : Std.U64)
    (mono_gap_ns : Option Std.U64)
    (socket_drop_delta missing_seq_count burst_gap_threshold_ns vm_delay_threshold_ns
      clock_step_tolerance_ns : Std.U64) :
    rx_classify.evaluate_rx_packet prev_kernel_rx_ns cur_kernel_rx_ns prev_userspace_rx_ns
      userspace_rx_ns mono_gap_ns socket_drop_delta missing_seq_count
      burst_gap_threshold_ns vm_delay_threshold_ns clock_step_tolerance_ns ⦃ _ => True ⦄ := by
  unfold rx_classify.evaluate_rx_packet
  simp only [core.option.Option.unwrap_or, lift]
  cases cur_kernel_rx_ns <;> step*

/-- End-to-end safety theorem: whenever consecutive kernel RX timestamps step backward
    (`cur_k < prev_k`), `evaluate_rx_packet` records `kernel_gap = .BackwardStep`,
    `kernel_rx_gap_ns = none`, `clock_step = true`, NEVER attributes `.WireBurst`,
    and attributes `.ClockStep` whenever socket drops and missing sequences are zero. -/
theorem evaluate_rx_packet_backward_kernel_never_wire_burst
    (prev_k cur_k : Std.U64)
    (prev_userspace_rx_ns : Option Std.U64)
    (userspace_rx_ns : Std.U64)
    (mono_gap_ns : Option Std.U64)
    (socket_drop_delta missing_seq_count burst_gap_threshold_ns vm_delay_threshold_ns
      clock_step_tolerance_ns : Std.U64)
    (hback : cur_k.val < prev_k.val) :
    rx_classify.evaluate_rx_packet (some prev_k) (some cur_k) prev_userspace_rx_ns
      userspace_rx_ns mono_gap_ns socket_drop_delta missing_seq_count
      burst_gap_threshold_ns vm_delay_threshold_ns clock_step_tolerance_ns ⦃ timing =>
      timing.kernel_gap = .BackwardStep ∧
      timing.kernel_rx_gap_ns = none ∧
      timing.clock_step = true ∧
      timing.attribution ≠ .WireBurst ∧
      (socket_drop_delta.val = 0 ∧ missing_seq_count.val = 0 →
        timing.attribution = .ClockStep) ⦄ := by
  unfold rx_classify.evaluate_rx_packet
  simp only [core.option.Option.unwrap_or, lift]
  step as ⟨kgap, _, _, hback_iff, _⟩
  have hkgap : kgap = .BackwardStep := hback_iff.mpr ⟨prev_k, cur_k, rfl, rfl, hback⟩
  step as ⟨kopt, _, hopt_none⟩
  have hkopt : kopt = none := hopt_none.mpr (Or.inl hkgap)
  step as ⟨qopt, _, _, _⟩
  step as ⟨cs, hcs_iff⟩
  have hcs : cs = true := hcs_iff.mpr (Or.inl hkgap)
  step as ⟨attr, _, _, hclk_iff, _, hburst_iff, _⟩
  refine ⟨hkgap, hkopt, hcs, ?_, ?_⟩
  · intro hwb
    have hcs_false : cs = false := (hburst_iff.mp hwb).2.2.1
    rw [hcs] at hcs_false
    exact Bool.noConfusion hcs_false
  · intro hd0 hm0
    exact hclk_iff.mpr ⟨hd0, hm0, hcs⟩

/-- End-to-end safety theorem: whenever the userspace dequeue timestamp precedes the kernel RX
    timestamp (`userspace_rx_ns < cur_k`), `evaluate_rx_packet` preserves `queue_delay_ns = none`
    (never saturating it to `some 0`), sets `clock_step = true`, NEVER attributes `.WireBurst`,
    and attributes `.ClockStep` whenever socket drops and missing sequences are zero. -/
theorem evaluate_rx_packet_backward_dequeue_preserves_none
    (prev_kernel_rx_ns : Option Std.U64)
    (cur_k : Std.U64)
    (prev_userspace_rx_ns : Option Std.U64)
    (userspace_rx_ns : Std.U64)
    (mono_gap_ns : Option Std.U64)
    (socket_drop_delta missing_seq_count burst_gap_threshold_ns vm_delay_threshold_ns
      clock_step_tolerance_ns : Std.U64)
    (hback : userspace_rx_ns.val < cur_k.val) :
    rx_classify.evaluate_rx_packet prev_kernel_rx_ns (some cur_k) prev_userspace_rx_ns
      userspace_rx_ns mono_gap_ns socket_drop_delta missing_seq_count
      burst_gap_threshold_ns vm_delay_threshold_ns clock_step_tolerance_ns ⦃ timing =>
      timing.queue_delay_ns = none ∧
      timing.clock_step = true ∧
      timing.attribution ≠ .WireBurst ∧
      (socket_drop_delta.val = 0 ∧ missing_seq_count.val = 0 →
        timing.attribution = .ClockStep) ⦄ := by
  unfold rx_classify.evaluate_rx_packet
  simp only [core.option.Option.unwrap_or, lift]
  step as ⟨kgap, _, _, _, _⟩
  step as ⟨kopt, _, _⟩
  step as ⟨qopt, _, _, hq_none⟩
  have hqopt : qopt = none := hq_none.mpr hback
  step as ⟨cs, hcs_iff⟩
  have hcs : cs = true := hcs_iff.mpr (Or.inr (Or.inl ⟨cur_k, rfl, hback⟩))
  step as ⟨attr, _, _, hclk_iff, _, hburst_iff, _⟩
  refine ⟨hqopt, hcs, ?_, ?_⟩
  · intro hwb
    have hcs_false : cs = false := (hburst_iff.mp hwb).2.2.1
    rw [hcs] at hcs_false
    exact Bool.noConfusion hcs_false
  · intro hd0 hm0
    exact hclk_iff.mpr ⟨hd0, hm0, hcs⟩

/-- End-to-end positive liveness theorem: on stable monotonic kernel and userspace timestamps
    with a genuinely compressed kernel inter-arrival gap (`cur_k - prev_k < burst_gap_threshold_ns`),
    low dequeue delay (`< vm_delay_threshold_ns` or `vm_delay_threshold_ns = 0`), and zero
    socket drops / missing sequences, `evaluate_rx_packet` clears `clock_step = false` and
    attributes `.WireBurst`. -/
theorem evaluate_rx_packet_stable_compression_wire_burst
    (prev_k cur_k : Std.U64)
    (prev_userspace_rx_ns : Option Std.U64)
    (userspace_rx_ns : Std.U64)
    (mono_gap_ns : Option Std.U64)
    (socket_drop_delta missing_seq_count burst_gap_threshold_ns vm_delay_threshold_ns
      clock_step_tolerance_ns : Std.U64)
    (hk_mono : prev_k.val ≤ cur_k.val)
    (hburst : cur_k.val - prev_k.val < burst_gap_threshold_ns.val)
    (hdeq : cur_k.val ≤ userspace_rx_ns.val)
    (hwall : ∀ prev_u, prev_userspace_rx_ns = some prev_u →
      prev_u.val ≤ userspace_rx_ns.val ∧
      (clock_step_tolerance_ns.val > 0 →
        ∀ mono, mono_gap_ns = some mono →
          let wall_gap := userspace_rx_ns.val - prev_u.val
          (if wall_gap ≥ mono.val then wall_gap - mono.val else mono.val - wall_gap) ≤
            clock_step_tolerance_ns.val))
    (hvm : vm_delay_threshold_ns.val = 0 ∨
      userspace_rx_ns.val - cur_k.val < vm_delay_threshold_ns.val)
    (hdrop : socket_drop_delta.val = 0)
    (hmiss : missing_seq_count.val = 0) :
    rx_classify.evaluate_rx_packet (some prev_k) (some cur_k) prev_userspace_rx_ns
      userspace_rx_ns mono_gap_ns socket_drop_delta missing_seq_count
      burst_gap_threshold_ns vm_delay_threshold_ns clock_step_tolerance_ns ⦃ timing =>
      (∃ g, timing.kernel_gap = .Valid g ∧
            timing.kernel_rx_gap_ns = some g ∧
            g.val = cur_k.val - prev_k.val) ∧
      (∃ q, timing.queue_delay_ns = some q ∧
            q.val = userspace_rx_ns.val - cur_k.val) ∧
      timing.clock_step = false ∧
      timing.attribution = .WireBurst ⦄ := by
  unfold rx_classify.evaluate_rx_packet
  simp only [core.option.Option.unwrap_or, lift]
  step as ⟨kgap, hvalid_ex, hvalid_iff, _, _⟩
  rcases hvalid_ex.mpr ⟨prev_k, cur_k, rfl, rfl, hk_mono⟩ with ⟨g, hkgap⟩
  rcases (hvalid_iff g).mp hkgap with ⟨p', c', hp', hc', _, hg_val⟩
  injection hp' with hp'
  injection hc' with hc'
  subst hp'
  subst hc'
  step as ⟨kopt, hkopt_some, _⟩
  have hkopt : kopt = some g := (hkopt_some g).mpr hkgap
  step as ⟨qopt, hq_ex, _, _⟩
  rcases hq_ex.mpr hdeq with ⟨q, hqopt, hq_val⟩
  step as ⟨cs, hcs_iff⟩
  have hcs_false : cs = false := by
    cases hcs : cs with
    | false => rfl
    | true =>
      exfalso
      rcases hcs_iff.mp hcs with hbk | ⟨k', hk', hlt⟩ | ⟨prev_u, hpu, hdisj⟩
      · rw [hkgap] at hbk
        exact rx_classify.KernelGap.noConfusion hbk
      · injection hk' with hk'
        subst hk'
        omega
      · obtain ⟨hle_u, hdiv_le⟩ := hwall prev_u hpu
        rcases hdisj with hlt_u | ⟨_, htol_pos, mono, hmono, hdiv_gt⟩
        · omega
        · have hle_tol := hdiv_le htol_pos mono hmono
          omega
  step as ⟨attr, _, _, _, _, hburst_iff, _⟩
  have hattr : attr = .WireBurst := by
    apply hburst_iff.mpr
    refine ⟨hdrop, hmiss, hcs_false, ?_, ⟨g, hkopt, by omega⟩⟩
    rw [hqopt]
    dsimp only
    rcases hvm with hvm0 | hvm_lt
    · omega
    · intro ⟨_, hge⟩
      have hq_lt : q.val < vm_delay_threshold_ns.val := by rw [hq_val]; exact hvm_lt
      omega
  exact ⟨⟨g, hkgap, hkopt, hg_val⟩, ⟨q, hqopt, hq_val⟩, hcs_false, hattr⟩

end SprinklerProofs.RxClassify
