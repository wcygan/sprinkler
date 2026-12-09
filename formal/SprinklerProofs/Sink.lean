import Aeneas
import SprinklerCore

/-!
# Verified Sink State-Machine Proofs (against Aeneas-extracted `sprinkler_core::sink`)

Proves panic-freedom, `MissingWindow` capacity bounds, `ClosingMissingLedger`
capacity bounds, membership-exact swap-remove, and window-transfer semantics,
`RetiredSessions` ring-buffer invariants and membership soundness, v2
`wire_session_id` reset characterization, v2 session switching at any sequence
number, delayed retired-session straggler immunity and closing-session missing
recovery, same-session non-reset guarantees, `on_invalid_magic` accounting,
in-order sequence progression, legacy `--multi-session` reset behavior, large
gap-skip handling, and `BurstTrackerCore` semantics directly on the Rust MIR
extracted from `crates/sprinkler-core/src/sink.rs`.
-/

open Aeneas Aeneas.Std Result
open sprinkler_core

namespace SprinklerProofs.Sink

private theorem spec_implies_exists_ok {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis _ _ => simp at h
  | div => simp at h

private theorem array_getElem_eq_getElem! {n : Std.Usize} (a : Array Std.U64 n)
    (i : Nat) (h : i < a.val.length) :
    a.val[i] = a[i]! := by
  simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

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

@[step]
theorem missing_window_remove_spec (mw : sink.MissingWindow) (seq : Std.U64)
    (hinv : mw.len.val ≤ 1024) :
    sink.MissingWindow.remove mw seq ⦃ (_, mw') => mw'.len.val ≤ 1024 ⦄ := by
  unfold sink.MissingWindow.remove sink.MissingWindow.remove_loop
  have hloop :
      loop (fun i1 => sink.MissingWindow.remove_loop.body mw seq i1) 0#usize
        ⦃ r => r.2.2.val ≤ 1024 ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun (k : Std.Usize) => mw.len.val - k.val)
      (inv := fun (k : Std.Usize) => k.val ≤ mw.len.val)
      (post := fun (r : Bool × Array Std.U64 1024#usize × Std.Usize) => r.2.2.val ≤ 1024)
    · intro k hk_le
      unfold sink.MissingWindow.remove_loop.body
      by_cases hlt : k < mw.len
      · simp only [hlt, ↓reduceIte]
        have hk_lt : k.val < mw.len.val := by scalar_tac
        step as ⟨elem, _⟩
        by_cases heq : elem = seq
        · simp only [heq, ↓reduceIte]
          step as ⟨last, hlast⟩
          step as ⟨_, _⟩
          step as ⟨_, _⟩
          omega
        · simp only [heq, ↓reduceIte]
          step as ⟨k1, hk1⟩
          exact ⟨by omega, by omega⟩
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        exact hinv
    · scalar_tac
  apply WP.spec_bind hloop
  intro ⟨_, _, len'⟩ hlen'
  simpa using hlen'

private theorem closing_ledger_insert_panic_free
    (cl : sink.ClosingMissingLedger) (sid seq : Std.U64) :
    sink.ClosingMissingLedger.insert cl sid seq ⦃ (inserted, cl') =>
      (inserted = true ↔ cl.len.val < 256) ∧
      (cl.len.val ≤ 256 → cl'.len.val ≤ 256) ∧
      (inserted = true →
        cl'.len.val = cl.len.val + 1 ∧
        cl'.sids[cl.len.val]! = sid ∧
        cl'.seqs[cl.len.val]! = seq ∧
        (∀ j : Nat, j < cl.len.val →
          cl'.sids[j]! = cl.sids[j]! ∧ cl'.seqs[j]! = cl.seqs[j]!)) ∧
      (inserted = false → cl' = cl) ⦄ := by
  unfold sink.ClosingMissingLedger.insert
  simp only [sink.CLOSING_LEDGER_CAP]
  by_cases hlt : cl.len < 256#usize
  · simp only [hlt, ↓reduceIte]
    have hlt_val : cl.len.val < 256 := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨len1, hlen1⟩
    refine ⟨⟨fun _ => hlt_val, fun _ => trivial⟩, fun _ => by omega, ?_, fun h => Bool.noConfusion h⟩
    intro _
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [ha]
      exact Array.getElem!_Nat_set_eq cl.sids cl.len cl.len.val sid
        ⟨rfl, by simp only [Array.length, Array.property]; scalar_tac⟩
    · rw [ha1]
      exact Array.getElem!_Nat_set_eq cl.seqs cl.len cl.len.val seq
        ⟨rfl, by simp only [Array.length, Array.property]; scalar_tac⟩
    · intro j hj
      rw [ha, ha1]
      exact ⟨Array.getElem!_Nat_set_ne cl.sids cl.len j sid (by omega),
        Array.getElem!_Nat_set_ne cl.seqs cl.len j seq (by omega)⟩
  · simp only [hlt, ↓reduceIte, WP.spec_ok]
    have hge : ¬ cl.len.val < 256 := by scalar_tac
    exact ⟨⟨fun h => Bool.noConfusion h, fun h => absurd h hge⟩, fun h => h,
      fun h => Bool.noConfusion h, fun _ => rfl⟩

/-- `ClosingMissingLedger.insert` never panics under `cl.len.val ≤ 256`, preserves
    `cl'.len.val ≤ 256`, succeeds iff `cl.len.val < 256`, records `(sid, seq)` at
    `cl.len.val` while preserving prior entries, and leaves `cl` unchanged when full. -/
@[step]
theorem closing_ledger_insert_spec (cl : sink.ClosingMissingLedger) (sid seq : Std.U64)
    (hinv : cl.len.val ≤ 256) :
    sink.ClosingMissingLedger.insert cl sid seq ⦃ (inserted, cl') =>
      cl'.len.val ≤ 256 ∧
      (inserted = true ↔ cl.len.val < 256) ∧
      (inserted = true →
        cl'.len.val = cl.len.val + 1 ∧
        cl'.sids[cl.len.val]! = sid ∧
        cl'.seqs[cl.len.val]! = seq ∧
        (∀ j : Nat, j < cl.len.val →
          cl'.sids[j]! = cl.sids[j]! ∧ cl'.seqs[j]! = cl.seqs[j]!)) ∧
      (inserted = false → cl' = cl) ⦄ := by
  exact WP.spec_mono (closing_ledger_insert_panic_free cl sid seq)
    (fun (_, _) ⟨hiff, hle, ht, hf⟩ => ⟨hle hinv, hiff, ht, hf⟩)

/-- `ClosingMissingLedger.remove` never panics under `cl.len.val ≤ 256`, preserves
    `cl'.len.val ≤ 256`, returns `true` iff `(sid, seq)` is stored in `[0, cl.len)`,
    decrements `len` by 1 on match, and leaves `cl` completely unchanged on miss. -/
@[step]
theorem closing_ledger_remove_spec (cl : sink.ClosingMissingLedger) (sid seq : Std.U64)
    (hinv : cl.len.val ≤ 256) :
    sink.ClosingMissingLedger.remove cl sid seq ⦃ (found, cl') =>
      cl'.len.val ≤ 256 ∧
      (found = true ↔
        ∃ idx : Nat, idx < cl.len.val ∧ cl.sids[idx]! = sid ∧ cl.seqs[idx]! = seq) ∧
      (found = true → cl'.len.val = cl.len.val - 1) ∧
      (found = false → cl' = cl) ⦄ := by
  unfold sink.ClosingMissingLedger.remove sink.ClosingMissingLedger.remove_loop
  have hloop :
      loop (fun i1 => sink.ClosingMissingLedger.remove_loop.body cl sid seq i1) 0#usize
        ⦃ r =>
          r.2.2.2.val ≤ 256 ∧
          (r.1 = true ↔
            ∃ idx : Nat, idx < cl.len.val ∧ cl.sids[idx]! = sid ∧ cl.seqs[idx]! = seq) ∧
          (r.1 = true → r.2.2.2.val = cl.len.val - 1) ∧
          (r.1 = false → r.2.1 = cl.sids ∧ r.2.2.1 = cl.seqs ∧ r.2.2.2 = cl.len) ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun (k : Std.Usize) => cl.len.val - k.val)
      (inv := fun (k : Std.Usize) =>
        k.val ≤ cl.len.val ∧
        ∀ j : Nat, j < k.val → ¬ (cl.sids[j]! = sid ∧ cl.seqs[j]! = seq))
      (post := fun (r : Bool × Array Std.U64 256#usize × Array Std.U64 256#usize × Std.Usize) =>
        r.2.2.2.val ≤ 256 ∧
        (r.1 = true ↔
          ∃ idx : Nat, idx < cl.len.val ∧ cl.sids[idx]! = sid ∧ cl.seqs[idx]! = seq) ∧
        (r.1 = true → r.2.2.2.val = cl.len.val - 1) ∧
        (r.1 = false → r.2.1 = cl.sids ∧ r.2.2.1 = cl.seqs ∧ r.2.2.2 = cl.len))
    · intro k ⟨hk_le, hnot⟩
      unfold sink.ClosingMissingLedger.remove_loop.body
      by_cases hlt : k < cl.len
      · simp only [hlt, ↓reduceIte]
        have hk_lt : k.val < cl.len.val := by scalar_tac
        have hk_bound_sids : k.val < cl.sids.length := by
          simp only [Array.length, Array.property]; scalar_tac
        have hk_bound_seqs : k.val < cl.seqs.length := by
          simp only [Array.length, Array.property]; scalar_tac
        step as ⟨s, hs⟩
        have hs_eq : s = cl.sids[k.val]! := by
          rw [hs, array_getElem_eq_getElem! cl.sids k.val hk_bound_sids]
        by_cases hsid : s = sid
        · simp only [hsid, ↓reduceIte]
          step as ⟨q, hq⟩
          have hq_eq : q = cl.seqs[k.val]! := by
            rw [hq, array_getElem_eq_getElem! cl.seqs k.val hk_bound_seqs]
          by_cases hseq : q = seq
          · simp only [hseq, ↓reduceIte]
            step as ⟨last, hlast⟩
            step as ⟨_, _⟩
            step as ⟨_, _⟩
            step as ⟨_, _⟩
            step as ⟨_, _⟩
            refine ⟨by omega,
              ⟨fun _ => ⟨k.val, hk_lt, hs_eq.symm.trans hsid, hq_eq.symm.trans hseq⟩,
                fun _ => trivial⟩,
              fun _ => by omega,
              fun h => Bool.noConfusion h⟩
          · simp only [hseq, ↓reduceIte]
            step as ⟨k1, hk1⟩
            refine ⟨by omega, ?_, by omega⟩
            intro j hj
            by_cases hjk : j < k.val
            · exact hnot j hjk
            · have hjeq : j = k.val := by omega
              subst hjeq
              intro ⟨_, hq_match⟩
              exact hseq (hq_eq.trans hq_match)
        · simp only [hsid, ↓reduceIte]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, by omega⟩
          intro j hj
          by_cases hjk : j < k.val
          · exact hnot j hjk
          · have hjeq : j = k.val := by omega
            subst hjeq
            intro ⟨hs_match, _⟩
            exact hsid (hs_eq.trans hs_match)
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hk_eq : k.val = cl.len.val := by scalar_tac
        refine ⟨hinv, ?_, fun h => Bool.noConfusion h, fun _ => ⟨trivial, trivial, trivial⟩⟩
        constructor
        · intro h; cases h
        · rintro ⟨idx, hidx_lt, hsid_m, hseq_m⟩
          exact False.elim (hnot idx (by omega) ⟨hsid_m, hseq_m⟩)
    · exact ⟨by scalar_tac, fun _ hj => by scalar_tac⟩
  apply WP.spec_bind hloop
  intro ⟨b, a, a1, len'⟩ ⟨hlen', hiff, htrue, hfalse⟩
  dsimp only at hlen' hiff htrue hfalse
  change ok (b, ({ sids := a, seqs := a1, len := len' } : sink.ClosingMissingLedger)) ⦃ _ ⦄
  simp only [WP.spec_ok]
  refine ⟨hlen', hiff, htrue, ?_⟩
  intro hb
  obtain ⟨ha, ha1, hlen_eq⟩ := hfalse hb
  subst ha ha1 hlen_eq
  rfl

private theorem closing_ledger_transfer_panic_free
    (cl : sink.ClosingMissingLedger) (sid : Std.U64) (mw : sink.MissingWindow) :
    sink.ClosingMissingLedger.transfer_from_window cl sid mw ⦃ cl' =>
      cl.len.val ≤ 256 →
        cl'.len.val ≤ 256 ∧
        cl'.len.val = min 256 (cl.len.val + min mw.len.val 1024) ∧
        (∀ j : Nat, j < cl.len.val →
          cl'.sids[j]! = cl.sids[j]! ∧ cl'.seqs[j]! = cl.seqs[j]!) ∧
        (∀ j : Nat, j < min mw.len.val 1024 → cl.len.val + j < 256 →
          cl'.sids[cl.len.val + j]! = sid ∧ cl'.seqs[cl.len.val + j]! = mw.seqs[j]!) ⦄ := by
  unfold sink.ClosingMissingLedger.transfer_from_window
    sink.ClosingMissingLedger.transfer_from_window_loop
  apply loop.spec_decr_nat
    (measure := fun (s : sink.ClosingMissingLedger × Std.Usize) =>
      min mw.len.val 1024 - s.2.val)
    (inv := fun (s : sink.ClosingMissingLedger × Std.Usize) =>
      s.2.val ≤ min mw.len.val 1024 ∧
      (cl.len.val ≤ 256 →
        s.1.len.val = min 256 (cl.len.val + s.2.val) ∧
        (∀ j : Nat, j < cl.len.val →
          s.1.sids[j]! = cl.sids[j]! ∧ s.1.seqs[j]! = cl.seqs[j]!) ∧
        (∀ j : Nat, j < s.2.val → cl.len.val + j < 256 →
          s.1.sids[cl.len.val + j]! = sid ∧ s.1.seqs[cl.len.val + j]! = mw.seqs[j]!)))
    (post := fun (cl' : sink.ClosingMissingLedger) =>
      cl.len.val ≤ 256 →
        cl'.len.val ≤ 256 ∧
        cl'.len.val = min 256 (cl.len.val + min mw.len.val 1024) ∧
        (∀ j : Nat, j < cl.len.val →
          cl'.sids[j]! = cl.sids[j]! ∧ cl'.seqs[j]! = cl.seqs[j]!) ∧
        (∀ j : Nat, j < min mw.len.val 1024 → cl.len.val + j < 256 →
          cl'.sids[cl.len.val + j]! = sid ∧ cl'.seqs[cl.len.val + j]! = mw.seqs[j]!))
  · intro ⟨cl1, k⟩ ⟨hk_le, hcl1⟩
    dsimp only at hk_le hcl1 ⊢
    unfold sink.ClosingMissingLedger.transfer_from_window_loop.body
    simp only [sink.MISSING_WINDOW_CAP]
    by_cases hlt_len : k < mw.len
    · simp only [hlt_len, ↓reduceIte]
      have hk_lt_len : k.val < mw.len.val := by scalar_tac
      by_cases hlt_cap : k < 1024#usize
      · simp only [hlt_cap, ↓reduceIte]
        have hk_lt_cap : k.val < 1024 := by scalar_tac
        have hk_bound : k.val < mw.seqs.length := by
          simp only [Array.length, Array.property]; scalar_tac
        step as ⟨seq, hseq⟩
        have hseq_eq : seq = mw.seqs[k.val]! := by
          rw [hseq, array_getElem_eq_getElem! mw.seqs k.val hk_bound]
        step with closing_ledger_insert_panic_free as ⟨ins, cl2, hins_iff, _, hins_t, hins_f⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro hcl_le
        obtain ⟨hcl1_len, hcl1_orig, hcl1_copied⟩ := hcl1 hcl_le
        cases ins
        · have hcl1_ge : ¬ cl1.len.val < 256 := fun h => Bool.noConfusion (hins_iff.mpr h)
          have hcl2_eq : cl2 = cl1 := hins_f rfl
          subst hcl2_eq
          refine ⟨by omega, hcl1_orig, ?_⟩
          intro j hj hfit
          exact hcl1_copied j (by omega) hfit
        · have hcl1_lt : cl1.len.val < 256 := hins_iff.mp rfl
          obtain ⟨hcl2_len, hcl2_sid, hcl2_seq, hcl2_pres⟩ := hins_t rfl
          have hcl1_val : cl1.len.val = cl.len.val + k.val := by omega
          refine ⟨by omega, ?_, ?_⟩
          · intro j hj
            obtain ⟨hs1, hq1⟩ := hcl1_orig j hj
            obtain ⟨hs2, hq2⟩ := hcl2_pres j (by omega)
            exact ⟨hs2.trans hs1, hq2.trans hq1⟩
          · intro j hj hfit
            by_cases hjk : j < k.val
            · obtain ⟨hs1, hq1⟩ := hcl1_copied j hjk hfit
              obtain ⟨hs2, hq2⟩ := hcl2_pres (cl.len.val + j) (by omega)
              exact ⟨hs2.trans hs1, hq2.trans hq1⟩
            · have hjeq : j = k.val := by omega
              subst hjeq
              rw [← hcl1_val]
              exact ⟨hcl2_sid, hcl2_seq.trans hseq_eq⟩
      · simp only [hlt_cap, ↓reduceIte, WP.spec_ok]
        have hk_ge_cap : ¬ k.val < 1024 := by scalar_tac
        have hk_eq : k.val = min mw.len.val 1024 := by omega
        intro hcl_le
        obtain ⟨h1, h2, h3⟩ := hcl1 hcl_le
        rw [hk_eq] at h1 h3
        exact ⟨by omega, h1, h2, h3⟩
    · simp only [hlt_len, ↓reduceIte, WP.spec_ok]
      have hk_ge_len : ¬ k.val < mw.len.val := by scalar_tac
      have hk_eq : k.val = min mw.len.val 1024 := by omega
      intro hcl_le
      obtain ⟨h1, h2, h3⟩ := hcl1 hcl_le
      rw [hk_eq] at h1 h3
      exact ⟨by omega, h1, h2, h3⟩
  · refine ⟨by scalar_tac, ?_⟩
    intro hcl_le
    refine ⟨by scalar_tac, fun _ _ => ⟨rfl, rfl⟩, fun _ hj => by scalar_tac⟩

/-- `ClosingMissingLedger.transfer_from_window` never panics under
    `cl.len.val ≤ 256 ∧ mw.len.val ≤ 1024`, preserves `cl'.len.val ≤ 256`,
    retains prior ledger entries, and appends window entries under `sid` up to cap 256. -/
@[step]
theorem closing_ledger_transfer_spec (cl : sink.ClosingMissingLedger) (sid : Std.U64)
    (mw : sink.MissingWindow)
    (hcl : cl.len.val ≤ 256)
    (hmw : mw.len.val ≤ 1024) :
    sink.ClosingMissingLedger.transfer_from_window cl sid mw ⦃ cl' =>
      cl'.len.val ≤ 256 ∧
      cl'.len.val = min 256 (cl.len.val + mw.len.val) ∧
      (∀ j : Nat, j < cl.len.val →
        cl'.sids[j]! = cl.sids[j]! ∧ cl'.seqs[j]! = cl.seqs[j]!) ∧
      (∀ j : Nat, j < mw.len.val → cl.len.val + j < 256 →
        cl'.sids[cl.len.val + j]! = sid ∧ cl'.seqs[cl.len.val + j]! = mw.seqs[j]!) ⦄ := by
  have hmin : min mw.len.val 1024 = mw.len.val := Nat.min_eq_left hmw
  exact WP.spec_mono (closing_ledger_transfer_panic_free cl sid mw) fun cl' hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hp hcl
    rw [hmin] at h2 h4
    exact ⟨h1, h2, h3, h4⟩

/-- `RetiredSessions.contains` never panics under `rs.len.val ≤ 16` and returns `true`
    if and only if `sid` is stored in `rs.ids` at some index `< rs.len.val`. -/
@[step]
theorem retired_sessions_contains_spec (rs : sink.RetiredSessions) (sid : Std.U64)
    (hinv : rs.len.val ≤ 16) :
    sink.RetiredSessions.contains rs sid ⦃ found =>
      found = true ↔ ∃ idx : Nat, idx < rs.len.val ∧ rs.ids[idx]! = sid ⦄ := by
  unfold sink.RetiredSessions.contains sink.RetiredSessions.contains_loop
  apply loop.spec_decr_nat
    (measure := fun (k : Std.Usize) => rs.len.val - k.val)
    (inv := fun (k : Std.Usize) => k.val ≤ rs.len.val ∧ ∀ j : Nat, j < k.val → rs.ids[j]! ≠ sid)
    (post := fun (found : Bool) => found = true ↔ ∃ idx : Nat, idx < rs.len.val ∧ rs.ids[idx]! = sid)
  · intro k ⟨hk_le, hnot⟩
    unfold sink.RetiredSessions.contains_loop.body
    by_cases hlt : k < rs.len
    · simp only [hlt, ↓reduceIte]
      have hk_lt_len : k.val < rs.len.val := by scalar_tac
      have hk_bound : k.val < rs.ids.length := by
        simp only [Array.length, Array.property]
        scalar_tac
      step as ⟨elem, helem⟩
      have helem_eq : elem = rs.ids[k.val]! := by
        rw [helem, array_getElem_eq_getElem! rs.ids k.val hk_bound]
      by_cases heq : elem = sid
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        exact ⟨fun _ => ⟨k.val, hk_lt_len, helem_eq.symm.trans heq⟩, fun _ => trivial⟩
      · simp only [heq, ↓reduceIte]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        by_cases hjk : j < k.val
        · exact hnot j hjk
        · have hjeq : j = k.val := by omega
          subst hjeq
          rw [← helem_eq]
          exact heq
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hk_eq : k.val = rs.len.val := by scalar_tac
      constructor
      · intro h; cases h
      · rintro ⟨idx, hidx_lt, hidx_eq⟩
        exact absurd hidx_eq (hnot idx (by omega))
  · exact ⟨by scalar_tac, fun _ hj => by scalar_tac⟩

private theorem retired_sessions_contains_eq_ok_true (rs : sink.RetiredSessions) (sid : Std.U64)
    (hinv : rs.len.val ≤ 16)
    (hex : ∃ idx : Nat, idx < rs.len.val ∧ rs.ids[idx]! = sid) :
    sink.RetiredSessions.contains rs sid = ok true := by
  obtain ⟨b, hb_eq, hb_iff⟩ := spec_implies_exists_ok (retired_sessions_contains_spec rs sid hinv)
  have hb_true : b = true := hb_iff.mpr hex
  subst hb_true
  exact hb_eq

/-- `RetiredSessions.insert` never panics under `rs.len.val ≤ 16 ∧ rs.next_slot.val < 16`,
    preserves both ring-buffer invariants across capacity growth and wrap-around, and
    guarantees `RetiredSessions.contains rs' sid = ok true`. -/
@[step]
theorem retired_sessions_insert_spec (rs : sink.RetiredSessions) (sid : Std.U64)
    (hlen : rs.len.val ≤ 16)
    (hslot : rs.next_slot.val < 16) :
    sink.RetiredSessions.insert rs sid ⦃ rs' =>
      rs'.len.val ≤ 16 ∧
      rs'.next_slot.val < 16 ∧
      sink.RetiredSessions.contains rs' sid = ok true ∧
      (∃ idx : Nat, idx < rs'.len.val ∧ rs'.ids[idx]! = sid) ⦄ := by
  unfold sink.RetiredSessions.insert
  simp only [sink.RETIRED_SESSIONS_CAP]
  step as ⟨found, hfound⟩
  cases found
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : rs.len < 16#usize
    · simp only [hcap, ↓reduceIte]
      have hlen_lt : rs.len.val < 16 := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨len1, hlen1⟩
      have hlen1_le : len1.val ≤ 16 := by omega
      have hex : ∃ idx : Nat, idx < len1.val ∧ a[idx]! = sid := by
        refine ⟨rs.len.val, by omega, ?_⟩
        rw [ha]
        exact Array.getElem!_Nat_set_eq rs.ids rs.len rs.len.val sid
          ⟨rfl, by simp only [Array.length, Array.property]; scalar_tac⟩
      exact ⟨hlen1_le, hslot,
        retired_sessions_contains_eq_ok_true { rs with ids := a, len := len1 } sid hlen1_le hex,
        hex⟩
    · simp only [hcap, ↓reduceIte]
      have hlen_eq : rs.len.val = 16 := by scalar_tac
      step as ⟨_, back, _, hback⟩
      step as ⟨next1, hnext1⟩
      have hex : ∃ idx : Nat, idx < rs.len.val ∧ (back sid)[idx]! = sid := by
        refine ⟨rs.next_slot.val, by omega, ?_⟩
        rw [hback]
        exact Array.getElem!_Nat_set_eq rs.ids rs.next_slot rs.next_slot.val sid
          ⟨rfl, by simp only [Array.length, Array.property]; scalar_tac⟩
      by_cases hwrap : next1 < 16#usize
      · simp only [hwrap, ↓reduceIte, WP.spec_ok]
        exact ⟨hlen, by scalar_tac,
          retired_sessions_contains_eq_ok_true { rs with ids := back sid, next_slot := next1 } sid hlen hex,
          hex⟩
      · simp only [hwrap, ↓reduceIte, WP.spec_ok]
        exact ⟨hlen, by scalar_tac,
          retired_sessions_contains_eq_ok_true { rs with ids := back sid, next_slot := 0#usize } sid hlen hex,
          hex⟩
  · simp only [↓reduceIte, WP.spec_ok]
    have hex : ∃ idx : Nat, idx < rs.len.val ∧ rs.ids[idx]! = sid := hfound.mp rfl
    exact ⟨hlen, hslot, retired_sessions_contains_eq_ok_true rs sid hlen hex, hex⟩

/-- Exact characterization of `sink.should_reset_session` across single-session mode,
    initial packets, v2 session-ID comparisons, and v1↔v2 protocol transitions. -/
theorem should_reset_session_v2_spec
    (multi_session : Bool) (seq tx_ns : Std.U64)
    (highest_seq last_tx_ns raw_rx_gap_ns active_session_id wire_session_id : Option Std.U64) :
    sink.should_reset_session multi_session seq tx_ns highest_seq last_tx_ns
      raw_rx_gap_ns active_session_id wire_session_id ⦃ b =>
      (multi_session = false → b = false) ∧
      (highest_seq = none → b = false) ∧
      (∀ hi a w, multi_session = true → highest_seq = some hi →
        active_session_id = some a → wire_session_id = some w →
        (b = true ↔ a ≠ w)) ∧
      (∀ hi, multi_session = true → highest_seq = some hi →
        ((active_session_id = none ∧ wire_session_id.isSome = true) ∨
         (active_session_id.isSome = true ∧ wire_session_id = none)) →
        b = true) ⦄ := by
  unfold sink.should_reset_session
  cases multi_session
  · simp [WP.spec_ok]
  · cases highest_seq with
    | none => simp [WP.spec_ok]
    | some hi =>
      cases active_session_id with
      | none =>
        cases wire_session_id with
        | none =>
          cases raw_rx_gap_ns <;> cases last_tx_ns <;> step*
        | some w => simp [WP.spec_ok]
      | some a =>
        cases wire_session_id with
        | none => simp [WP.spec_ok]
        | some w =>
          simp [WP.spec_ok, bne_iff_ne]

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
    (multi_session : Bool) (raw_rx_gap_ns wire_session_id : Option Std.U64)
    (hnone : st.highest_seq = none) :
    sink.SinkSeqState.on_stamped st seq tx_ns multi_session raw_rx_gap_ns wire_session_id
      ⦃ ((outcome, tx_gap), st') =>
      outcome = .FirstPacket ∧
      tx_gap = none ∧
      st'.received = st.received.saturating_add 1#u64 ∧
      st'.highest_seq = some seq ∧
      st'.active_session_id = wire_session_id ∧
      st'.missing = st.missing ∧
      st'.out_of_order = st.out_of_order ⦄ := by
  unfold sink.SinkSeqState.on_stamped sink.should_reset_session
  simp only [hnone, core.num.U64.saturating_add, lift]
  cases multi_session <;> step*

theorem on_stamped_inorder (st : sink.SinkSeqState) (hi seq tx_ns : Std.U64)
    (raw_rx_gap_ns wire_session_id : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hlt : hi.val < 18446744073709551615)
    (hnext : seq.val = hi.val + 1) :
    sink.SinkSeqState.on_stamped st seq tx_ns false raw_rx_gap_ns wire_session_id
      ⦃ ((outcome, _), st') =>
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
    (hge : hi.val ≥ 64)
    (hret_len : st.retired_sessions.len.val ≤ 16)
    (hret_slot : st.retired_sessions.next_slot.val < 16) :
    sink.SinkSeqState.on_stamped st 0#u64 tx_ns true raw_rx_gap_ns none
      ⦃ ((outcome, tx_gap), st') =>
      outcome = .SessionReset hi ∧
      tx_gap = none ∧
      st'.session_resets = st.session_resets.saturating_add 1#u64 ∧
      st'.highest_seq = some 0#u64 ∧
      st'.active_session_id = none ∧
      st'.missing_window.len = 0#usize ∧
      st'.out_of_order = st.out_of_order ∧
      st'.retired_sessions.len.val ≤ 16 ∧
      st'.retired_sessions.next_slot.val < 16 ∧
      (st.closing_ledger.len.val ≤ 256 → st'.closing_ledger.len.val ≤ 256) ⦄ := by
  unfold sink.SinkSeqState.on_stamped sink.should_reset_session
  simp only [hhi, ↓reduceIte, sink.SESSION_RESET_MIN_HI, sink.SESSION_RESET_IDLE_NS,
    core.num.U64.saturating_add, core.option.Option.unwrap_or, lift, bind_ok]
  have hge' : hi ≥ 64#u64 := by scalar_tac
  cases hact : st.active_session_id with
  | none =>
    cases raw_rx_gap_ns <;> simp only [hge', ↓reduceIte] <;> step*
  | some old_sid =>
    simp only [↓reduceIte, bind_ok]
    step as ⟨rs', hrs_len, hrs_slot, _, _⟩
    step with closing_ledger_transfer_panic_free as ⟨cl', hcl'⟩
    step as ⟨mw', hmw'⟩
    exact ⟨hmw', hrs_len, hrs_slot, fun h => (hcl' h).1⟩

/-- Headline v2 session-boundary theorem: under `--multi-session`, when a packet
    arrives from a new, non-retired v2 `wire_session_id = some sid2` (`sid2 ≠ sid1`),
    `on_stamped` resets cleanly to `sid2` for **any** `seq` (including `seq = 1` or
    `seq ≤ hi`), **any** previous `hi` (including `hi < 64`), and **any** `raw_rx_gap_ns`,
    retires `sid1`, transfers pending `missing_window` entries into `closing_ledger` under
    `sid1`, clears `missing_window`, and preserves `retired_sessions` and `closing_ledger`
    bounds without corrupting `out_of_order`, `missing`, or `stale_session_packets`. -/
theorem on_stamped_v2_session_switch_resets_any_seq
    (st : sink.SinkSeqState) (hi seq tx_ns sid1 sid2 : Std.U64)
    (raw_rx_gap_ns : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hactive : st.active_session_id = some sid1)
    (hne : sid2 ≠ sid1)
    (hret_len : st.retired_sessions.len.val ≤ 16)
    (hret_slot : st.retired_sessions.next_slot.val < 16)
    (hnot_retired : sink.RetiredSessions.contains st.retired_sessions sid2 = ok false) :
    sink.SinkSeqState.on_stamped st seq tx_ns true raw_rx_gap_ns (some sid2)
      ⦃ ((outcome, tx_gap), st') =>
      outcome = .SessionReset hi ∧
      tx_gap = none ∧
      st'.received = st.received.saturating_add 1#u64 ∧
      st'.active_session_id = some sid2 ∧
      st'.highest_seq = some seq ∧
      st'.last_tx_ns = some tx_ns ∧
      st'.missing_window.len = 0#usize ∧
      st'.session_resets = st.session_resets.saturating_add 1#u64 ∧
      st'.out_of_order = st.out_of_order ∧
      st'.missing = st.missing ∧
      st'.stale_session_packets = st.stale_session_packets ∧
      st'.retired_sessions.len.val ≤ 16 ∧
      st'.retired_sessions.next_slot.val < 16 ∧
      sink.RetiredSessions.contains st'.retired_sessions sid1 = ok true ∧
      (st.closing_ledger.len.val ≤ 256 →
        st'.closing_ledger.len.val ≤ 256 ∧
        (∀ j : Nat, j < min st.missing_window.len.val 1024 →
          st.closing_ledger.len.val + j < 256 →
          st'.closing_ledger.sids[st.closing_ledger.len.val + j]! = sid1 ∧
          st'.closing_ledger.seqs[st.closing_ledger.len.val + j]! = st.missing_window.seqs[j]!)) ⦄ := by
  unfold sink.SinkSeqState.on_stamped sink.should_reset_session
  have hbne21 : (sid2 != sid1) = true := bne_iff_ne.mpr hne
  have hbne12 : (sid1 != sid2) = true := bne_iff_ne.mpr hne.symm
  simp only [hhi, hactive, hbne21, hbne12, hnot_retired, Bool.false_eq_true, ↓reduceIte,
    core.num.U64.saturating_add, core.option.Option.unwrap_or, lift, bind_ok]
  step as ⟨rs', hrs_len, hrs_slot, hrs_cont, _⟩
  step with closing_ledger_transfer_panic_free as ⟨cl', hcl'⟩
  step as ⟨mw', hmw'⟩
  exact ⟨hmw', hrs_len, hrs_slot, hrs_cont, fun h => ⟨(hcl' h).1, (hcl' h).2.2.2⟩⟩

/-- Complete characterization of retired-session straggler handling under `--multi-session`:
    a delayed packet carrying a retired `wire_session_id = some stale_sid ≠ active_sid`
    is classified as `StaleSessionPacket stale_sid active_sid recovered` with `tx_gap = none`,
    where `recovered = true` iff `(stale_sid, seq)` was present in `closing_ledger`.
    Reconciles `missing` by 1 and shrinks `closing_ledger` by 1 iff `recovered = true`,
    leaves both `missing` and `closing_ledger` unchanged iff `recovered = false` (covering
    duplicate stragglers and wrong-session isolation), and always preserves all active-session
    state unchanged. -/
theorem on_stamped_v2_retired_straggler_preserves_active_session
    (st : sink.SinkSeqState) (hi seq tx_ns active_sid stale_sid : Std.U64)
    (raw_rx_gap_ns : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hactive : st.active_session_id = some active_sid)
    (hne : stale_sid ≠ active_sid)
    (hretired : sink.RetiredSessions.contains st.retired_sessions stale_sid = ok true)
    (hcl : st.closing_ledger.len.val ≤ 256) :
    sink.SinkSeqState.on_stamped st seq tx_ns true raw_rx_gap_ns (some stale_sid)
      ⦃ ((outcome, tx_gap), st') =>
      ∃ recovered,
        outcome = .StaleSessionPacket stale_sid active_sid recovered ∧
        tx_gap = none ∧
        (recovered = true ↔
          ∃ idx : Nat, idx < st.closing_ledger.len.val ∧
            st.closing_ledger.sids[idx]! = stale_sid ∧
            st.closing_ledger.seqs[idx]! = seq) ∧
        (recovered = true →
          st'.missing = st.missing.saturating_sub 1#u64 ∧
          st'.closing_ledger.len.val = st.closing_ledger.len.val - 1) ∧
        (recovered = false →
          st'.missing = st.missing ∧
          st'.closing_ledger = st.closing_ledger) ∧
        st'.closing_ledger.len.val ≤ 256 ∧
        st'.stale_session_packets = st.stale_session_packets.saturating_add 1#u64 ∧
        st'.received = st.received.saturating_add 1#u64 ∧
        st'.active_session_id = st.active_session_id ∧
        st'.highest_seq = st.highest_seq ∧
        st'.last_tx_ns = st.last_tx_ns ∧
        st'.out_of_order = st.out_of_order ∧
        st'.session_resets = st.session_resets ∧
        st'.missing_window = st.missing_window ∧
        st'.retired_sessions = st.retired_sessions ⦄ := by
  unfold sink.SinkSeqState.on_stamped
  have hbne : (stale_sid != active_sid) = true := bne_iff_ne.mpr hne
  simp only [hhi, hactive, hbne, hretired, ↓reduceIte,
    core.num.U64.saturating_add, core.num.U64.saturating_sub, lift, bind_ok]
  step as ⟨recovered, cml', hcml_le, hrec_iff, hrec_t, hrec_f⟩
  cases recovered
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨false, rfl, rfl, hrec_iff, fun h => Bool.noConfusion h,
      fun _ => ⟨rfl, hrec_f rfl⟩, hcml_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte, WP.spec_ok]
    exact ⟨true, rfl, rfl, hrec_iff, fun _ => ⟨rfl, hrec_t rfl⟩,
      fun h => Bool.noConfusion h, hcml_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Headline closing-session recovery theorem: under `--multi-session`, when a delayed
    packet from a retired session matches a pending `(stale_sid, seq)` entry in
    `closing_ledger`, `on_stamped` classifies it as `StaleSessionPacket stale_sid active_sid true`,
    decrements `missing` by 1, removes the entry from `closing_ledger`, increments
    `received` and `stale_session_packets`, and leaves all active-session state unchanged. -/
theorem on_stamped_v2_boundary_straggler_reconciles_closing_loss
    (st : sink.SinkSeqState) (hi seq tx_ns active_sid stale_sid : Std.U64)
    (raw_rx_gap_ns : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hactive : st.active_session_id = some active_sid)
    (hne : stale_sid ≠ active_sid)
    (hcl : st.closing_ledger.len.val ≤ 256)
    (hretired : sink.RetiredSessions.contains st.retired_sessions stale_sid = ok true)
    (hmatch : ∃ idx : Nat, idx < st.closing_ledger.len.val ∧
      st.closing_ledger.sids[idx]! = stale_sid ∧ st.closing_ledger.seqs[idx]! = seq) :
    sink.SinkSeqState.on_stamped st seq tx_ns true raw_rx_gap_ns (some stale_sid)
      ⦃ ((outcome, tx_gap), st') =>
      outcome = .StaleSessionPacket stale_sid active_sid true ∧
      tx_gap = none ∧
      st'.missing = st.missing.saturating_sub 1#u64 ∧
      st'.received = st.received.saturating_add 1#u64 ∧
      st'.stale_session_packets = st.stale_session_packets.saturating_add 1#u64 ∧
      st'.closing_ledger.len.val = st.closing_ledger.len.val - 1 ∧
      st'.closing_ledger.len.val ≤ 256 ∧
      st'.active_session_id = st.active_session_id ∧
      st'.highest_seq = st.highest_seq ∧
      st'.last_tx_ns = st.last_tx_ns ∧
      st'.out_of_order = st.out_of_order ∧
      st'.session_resets = st.session_resets ∧
      st'.missing_window = st.missing_window ∧
      st'.retired_sessions = st.retired_sessions ⦄ := by
  exact WP.spec_mono
    (on_stamped_v2_retired_straggler_preserves_active_session st hi seq tx_ns active_sid
      stale_sid raw_rx_gap_ns hhi hactive hne hretired hcl)
    fun ((outcome, tx_gap), st') ⟨rec, hout, hgap, hiff, hrec_t, _, hcl_le,
        hstale, hrecv, hact, hhi', htx, hooo, hres, hmw, hret⟩ => by
      have hrec : rec = true := hiff.mpr hmatch
      subst hrec
      obtain ⟨hmiss, hcl_len⟩ := hrec_t rfl
      exact ⟨hout, hgap, hmiss, hrecv, hstale, hcl_len, hcl_le,
        hact, hhi', htx, hooo, hres, hmw, hret⟩

/-- Unmatched retired-session straggler isolation: when `(stale_sid, seq)` is absent from
    `closing_ledger` (e.g., duplicate straggler or sequence belonging to a different session),
    `on_stamped` returns `StaleSessionPacket stale_sid active_sid false` with `tx_gap = none`
    and leaves `missing`, `closing_ledger`, and all active-session state unchanged. -/
theorem on_stamped_v2_retired_straggler_unmatched_leaves_missing_unchanged
    (st : sink.SinkSeqState) (hi seq tx_ns active_sid stale_sid : Std.U64)
    (raw_rx_gap_ns : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hactive : st.active_session_id = some active_sid)
    (hne : stale_sid ≠ active_sid)
    (hcl : st.closing_ledger.len.val ≤ 256)
    (hretired : sink.RetiredSessions.contains st.retired_sessions stale_sid = ok true)
    (hunmatched : ∀ idx : Nat, idx < st.closing_ledger.len.val →
      ¬ (st.closing_ledger.sids[idx]! = stale_sid ∧ st.closing_ledger.seqs[idx]! = seq)) :
    sink.SinkSeqState.on_stamped st seq tx_ns true raw_rx_gap_ns (some stale_sid)
      ⦃ ((outcome, tx_gap), st') =>
      outcome = .StaleSessionPacket stale_sid active_sid false ∧
      tx_gap = none ∧
      st'.missing = st.missing ∧
      st'.received = st.received.saturating_add 1#u64 ∧
      st'.stale_session_packets = st.stale_session_packets.saturating_add 1#u64 ∧
      st'.closing_ledger = st.closing_ledger ∧
      st'.active_session_id = st.active_session_id ∧
      st'.highest_seq = st.highest_seq ∧
      st'.last_tx_ns = st.last_tx_ns ∧
      st'.out_of_order = st.out_of_order ∧
      st'.session_resets = st.session_resets ∧
      st'.missing_window = st.missing_window ∧
      st'.retired_sessions = st.retired_sessions ⦄ := by
  exact WP.spec_mono
    (on_stamped_v2_retired_straggler_preserves_active_session st hi seq tx_ns active_sid
      stale_sid raw_rx_gap_ns hhi hactive hne hretired hcl)
    fun ((outcome, tx_gap), st') ⟨rec, hout, hgap, hiff, _, hrec_f, _,
        hstale, hrecv, hact, hhi', htx, hooo, hres, hmw, hret⟩ => by
      have hrec : rec = false := by
        cases rec with
        | false => rfl
        | true =>
          obtain ⟨idx, hlt, hs, hq⟩ := hiff.mp rfl
          exact absurd ⟨hs, hq⟩ (hunmatched idx hlt)
      subst hrec
      obtain ⟨hmiss, hcl_eq⟩ := hrec_f rfl
      exact ⟨hout, hgap, hmiss, hrecv, hstale, hcl_eq,
        hact, hhi', htx, hooo, hres, hmw, hret⟩

private theorem on_stamped_loop9_spec (mw : sink.MissingWindow) (hi gap : Std.U64)
    (hmw : mw.len.val ≤ 1024)
    (hbound : hi.val + 1 + gap.val ≤ U64.max) :
    sink.SinkSeqState.on_stamped_loop9 mw hi gap 0#u64 ⦃ mw' => mw'.len.val ≤ 1024 ⦄ := by
  unfold sink.SinkSeqState.on_stamped_loop9
  apply loop.spec_decr_nat
    (measure := fun (s : sink.MissingWindow × Std.U64) => gap.val - s.2.val)
    (inv := fun (s : sink.MissingWindow × Std.U64) => s.1.len.val ≤ 1024 ∧ s.2.val ≤ gap.val)
    (post := fun (mw' : sink.MissingWindow) => mw'.len.val ≤ 1024)
  · intro ⟨mw1, k⟩ ⟨hmw1, hk_le⟩
    unfold sink.SinkSeqState.on_stamped_loop9.body
    by_cases hlt : k < gap
    · simp only [hlt, ↓reduceIte]
      have hk_lt : k.val < gap.val := by scalar_tac
      step as ⟨i, hi_eq⟩
      step as ⟨i1, hi1_eq⟩
      step as ⟨_, mw2, hmw2, _⟩
      step as ⟨k1, hk1_eq⟩
      exact ⟨hmw2, by omega, by omega⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact hmw1
  · exact ⟨hmw, by scalar_tac⟩

private theorem on_stamped_loop11_spec (mw : sink.MissingWindow) (hi gap : Std.U64)
    (hmw : mw.len.val ≤ 1024)
    (hbound : hi.val + 1 + gap.val ≤ U64.max) :
    sink.SinkSeqState.on_stamped_loop11 mw hi gap 0#u64 ⦃ mw' => mw'.len.val ≤ 1024 ⦄ := by
  unfold sink.SinkSeqState.on_stamped_loop11
  apply loop.spec_decr_nat
    (measure := fun (s : sink.MissingWindow × Std.U64) => gap.val - s.2.val)
    (inv := fun (s : sink.MissingWindow × Std.U64) => s.1.len.val ≤ 1024 ∧ s.2.val ≤ gap.val)
    (post := fun (mw' : sink.MissingWindow) => mw'.len.val ≤ 1024)
  · intro ⟨mw1, k⟩ ⟨hmw1, hk_le⟩
    unfold sink.SinkSeqState.on_stamped_loop11.body
    by_cases hlt : k < gap
    · simp only [hlt, ↓reduceIte]
      have hk_lt : k.val < gap.val := by scalar_tac
      step as ⟨i, hi_eq⟩
      step as ⟨i1, hi1_eq⟩
      step as ⟨_, mw2, hmw2, _⟩
      step as ⟨k1, hk1_eq⟩
      exact ⟨hmw2, by omega, by omega⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact hmw1
  · exact ⟨hmw, by scalar_tac⟩

/-- Headline Fix-2 theorem (same-session non-reset guarantee): when an active v2 session
    `some sid` receives another packet with the same `wire_session_id = some sid`,
    `on_stamped` never triggers `SessionReset` (or `StaleSessionPacket`) even under
    `multi_session = true`, `seq = 0`, and arbitrary `raw_rx_gap_ns`, preserving
    `session_resets`, `active_session_id = some sid`, `stale_session_packets`,
    `retired_sessions`, and `missing_window.len.val ≤ 1024`. -/
theorem on_stamped_v2_same_session_never_resets
    (st : sink.SinkSeqState) (hi seq tx_ns sid : Std.U64)
    (multi_session : Bool) (raw_rx_gap_ns : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hactive : st.active_session_id = some sid)
    (hmw : st.missing_window.len.val ≤ 1024) :
    sink.SinkSeqState.on_stamped st seq tx_ns multi_session raw_rx_gap_ns (some sid)
      ⦃ ((outcome, _), st') =>
      (∀ prev_hi, outcome ≠ .SessionReset prev_hi) ∧
      (∀ p a r, outcome ≠ .StaleSessionPacket p a r) ∧
      st'.received = st.received.saturating_add 1#u64 ∧
      st'.session_resets = st.session_resets ∧
      st'.active_session_id = some sid ∧
      st'.stale_session_packets = st.stale_session_packets ∧
      st'.retired_sessions = st.retired_sessions ∧
      st'.closing_ledger = st.closing_ledger ∧
      st'.missing_window.len.val ≤ 1024 ⦄ := by
  have hmax_num : core.num.U64.MAX.val = 18446744073709551615 := by
    unfold core.num.U64.MAX
    change U64.rMax % 2 ^ 64 = 18446744073709551615
    decide
  have hmax : core.num.U64.MAX.val = U64.max := by
    rw [hmax_num]
    scalar_tac
  have hsat_eq : ∀ (h : hi < core.num.U64.MAX),
      (UScalar.saturating_add hi 1#u64).val = hi.val + 1 := by
    intro hlt
    have hlt_val : hi.val < 18446744073709551615 := by
      have : hi.val < core.num.U64.MAX.val := by scalar_tac
      omega
    simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max] at hlt_val ⊢
    have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl
    have h1v : (1#u64).bv.toNat = 1 := rfl
    rw [h2, h1v]
    omega
  unfold sink.SinkSeqState.on_stamped sink.should_reset_session
  simp only [hhi, hactive, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    core.num.U64.saturating_add, core.num.U64.saturating_sub, lift, bind_ok]
  cases multi_session
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases heq : seq = UScalar.saturating_add hi 1#u64
    · simp only [heq, ↓reduceIte]
      by_cases hlt : hi < core.num.U64.MAX
      · simp only [hlt, ↓reduceIte]
        cases st.last_tx_ns <;> step*
      · simp only [hlt, ↓reduceIte]
        have hnotgt : ¬ (UScalar.saturating_add hi 1#u64 > hi) := by
          have hhi_max : hi.val = U64.max := by scalar_tac
          have hle : (UScalar.saturating_add hi 1#u64).val ≤ U64.max := by scalar_tac
          scalar_tac
        simp only [hnotgt, ↓reduceIte]
        step as ⟨recovered, mw', hmw'⟩
        cases recovered <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;>
          refine ⟨fun _ h => sink.SeqOutcome.noConfusion h,
            fun _ _ _ h => sink.SeqOutcome.noConfusion h,
            rfl, rfl, rfl, rfl, rfl, rfl, hmw'⟩
    · simp only [heq, ↓reduceIte]
      by_cases hgt : seq > hi
      · simp only [hgt, ↓reduceIte]
        have hlt_max : hi < core.num.U64.MAX := by scalar_tac
        have hsat1 : (UScalar.saturating_add hi 1#u64).val = hi.val + 1 := hsat_eq hlt_max
        have hne_val : seq.val ≠ hi.val + 1 := by
          intro h
          apply heq
          apply UScalar.eq_of_val_eq
          omega
        have hge2 : seq.val ≥ hi.val + 2 := by scalar_tac
        step as ⟨d, hd⟩
        step as ⟨gap, hgap⟩
        by_cases hle_cap : gap ≤ UScalar.cast UScalarTy.U64 sink.MISSING_WINDOW_CAP
        · simp only [hle_cap, ↓reduceIte]
          step with on_stamped_loop11_spec as ⟨mw', hmw'⟩
          cases st.last_tx_ns <;> step*
        · simp only [hle_cap, ↓reduceIte]
          cases st.last_tx_ns <;> step*
      · simp only [hgt, ↓reduceIte]
        step as ⟨recovered, mw', hmw'⟩
        cases recovered <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;>
          refine ⟨fun _ h => sink.SeqOutcome.noConfusion h,
            fun _ _ _ h => sink.SeqOutcome.noConfusion h,
            rfl, rfl, rfl, rfl, rfl, rfl, hmw'⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases heq : seq = UScalar.saturating_add hi 1#u64
    · simp only [heq, ↓reduceIte]
      by_cases hlt : hi < core.num.U64.MAX
      · simp only [hlt, ↓reduceIte]
        cases st.last_tx_ns <;> step*
      · simp only [hlt, ↓reduceIte]
        have hnotgt : ¬ (UScalar.saturating_add hi 1#u64 > hi) := by
          have hhi_max : hi.val = U64.max := by scalar_tac
          have hle : (UScalar.saturating_add hi 1#u64).val ≤ U64.max := by scalar_tac
          scalar_tac
        simp only [hnotgt, ↓reduceIte]
        step as ⟨recovered, mw', hmw'⟩
        cases recovered <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;>
          refine ⟨fun _ h => sink.SeqOutcome.noConfusion h,
            fun _ _ _ h => sink.SeqOutcome.noConfusion h,
            rfl, rfl, rfl, rfl, rfl, rfl, hmw'⟩
    · simp only [heq, ↓reduceIte]
      by_cases hgt : seq > hi
      · simp only [hgt, ↓reduceIte]
        have hlt_max : hi < core.num.U64.MAX := by scalar_tac
        have hsat1 : (UScalar.saturating_add hi 1#u64).val = hi.val + 1 := hsat_eq hlt_max
        have hne_val : seq.val ≠ hi.val + 1 := by
          intro h
          apply heq
          apply UScalar.eq_of_val_eq
          omega
        have hge2 : seq.val ≥ hi.val + 2 := by scalar_tac
        step as ⟨d, hd⟩
        step as ⟨gap, hgap⟩
        by_cases hle_cap : gap ≤ UScalar.cast UScalarTy.U64 sink.MISSING_WINDOW_CAP
        · simp only [hle_cap, ↓reduceIte]
          step with on_stamped_loop9_spec as ⟨mw', hmw'⟩
          cases st.last_tx_ns <;> step*
        · simp only [hle_cap, ↓reduceIte]
          cases st.last_tx_ns <;> step*
      · simp only [hgt, ↓reduceIte]
        step as ⟨recovered, mw', hmw'⟩
        cases recovered <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;>
          refine ⟨fun _ h => sink.SeqOutcome.noConfusion h,
            fun _ _ _ h => sink.SeqOutcome.noConfusion h,
            rfl, rfl, rfl, rfl, rfl, rfl, hmw'⟩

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
    (raw_rx_gap_ns wire_session_id : Option Std.U64)
    (hhi : st.highest_seq = some hi)
    (hgap_gt : seq.val > hi.val + 1025) :
    sink.SinkSeqState.on_stamped st seq tx_ns false raw_rx_gap_ns wire_session_id
      ⦃ ((outcome, _), st') =>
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
