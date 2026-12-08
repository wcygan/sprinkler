/-!
# Pacer Schedule, Slip Policy, and Gap-Log Accounting Verification (`src/pacer.rs`)

Formalizes:
1. `PacerSchedule::advance` and its no-catch-up-burst slip policy.
2. Uncapped gap-log streaming invariant (`logged_entries == summary.long_gaps`).
-/

namespace Sprinkler.Pacer

inductive AdvanceOutcome where
  | normal
  | slipped
  deriving DecidableEq, Repr

/-- Pure pacing schedule state mirroring `pacer::PacerSchedule`. -/
structure PacerSchedule where
  interval     : Nat
  nextDeadline : Nat
  slippedSlots : Nat
  deriving DecidableEq, Repr

def PacerSchedule.init (start interval : Nat) : PacerSchedule :=
  { interval, nextDeadline := start, slippedSlots := 0 }

/-- Mirrors `PacerSchedule::advance(now)`:
    - If `now > nextDeadline + interval`: reset `nextDeadline := now + interval`, increment `slippedSlots`.
    - Otherwise: `nextDeadline := nextDeadline + interval`. -/
def PacerSchedule.advance (s : PacerSchedule) (now : Nat) : PacerSchedule × AdvanceOutcome :=
  if now > s.nextDeadline + s.interval then
    ({ s with nextDeadline := now + s.interval, slippedSlots := s.slippedSlots + 1 }, .slipped)
  else
    ({ s with nextDeadline := s.nextDeadline + s.interval }, .normal)

/-- No catch-up burst: after any advance (normal or slipped), the next deadline is NEVER in the past
    relative to `now` (`nextDeadline' ≥ now`). -/
theorem advance_no_catchup_burst (s : PacerSchedule) (now : Nat) :
    now ≤ (s.advance now).1.nextDeadline := by
  unfold PacerSchedule.advance
  split <;> simp <;> omega

/-- On a slip (OS scheduling stall), the next deadline is strictly in the future (`now + interval`). -/
theorem advance_slip_resets_future (s : PacerSchedule) (now : Nat)
    (hpos : 0 < s.interval) (hstall : now > s.nextDeadline + s.interval) :
    (s.advance now).2 = .slipped ∧
    (s.advance now).1.nextDeadline = now + s.interval ∧
    now < (s.advance now).1.nextDeadline ∧
    (s.advance now).1.slippedSlots = s.slippedSlots + 1 := by
  unfold PacerSchedule.advance
  simp only [hstall, ↓reduceIte, true_and, and_true]
  omega

/-- Every advance pushes `nextDeadline` forward by at least `interval`. -/
theorem advance_monotone_step (s : PacerSchedule) (now : Nat) :
    s.nextDeadline + s.interval ≤ (s.advance now).1.nextDeadline := by
  unfold PacerSchedule.advance
  split <;> simp <;> omega

/-- Strict monotonicity of deadlines whenever `interval > 0`. -/
theorem advance_strictly_increasing (s : PacerSchedule) (now : Nat) (hpos : 0 < s.interval) :
    s.nextDeadline < (s.advance now).1.nextDeadline := by
  have h := advance_monotone_step s now
  omega

/-- `interval` is preserved across `advance`. -/
theorem advance_preserves_interval (s : PacerSchedule) (now : Nat) :
    (s.advance now).1.interval = s.interval := by
  unfold PacerSchedule.advance
  split <;> rfl

/-- Exact slip counter accounting: increments by 1 iff `.slipped`, unchanged iff `.normal`. -/
theorem advance_slipped_counter_exact (s : PacerSchedule) (now : Nat) :
    match s.advance now with
    | (s', .slipped) => s'.slippedSlots = s.slippedSlots + 1
    | (s', .normal)  => s'.slippedSlots = s.slippedSlots := by
  unfold PacerSchedule.advance
  by_cases h : now > s.nextDeadline + s.interval <;> simp [h]

/-- Run `advance` across a trace of send timestamps. -/
def runSchedule (s : PacerSchedule) : List Nat → PacerSchedule
  | [] => s
  | t :: ts => runSchedule (s.advance t).1 ts

/-- Steady cadence predicate: no tick stalls past `nextDeadline + interval`. -/
def noStalls : PacerSchedule → List Nat → Prop
  | _, [] => True
  | s, t :: ts => t ≤ s.nextDeadline + s.interval ∧ noStalls (s.advance t).1 ts

/-- Steady cadence theorem: if no tick stalls past `nextDeadline + interval`,
    after `ts.length` ticks `nextDeadline = start + ts.length * interval` and `slippedSlots = 0`. -/
theorem runSchedule_steady_cadence (s : PacerSchedule) (ts : List Nat)
    (h : noStalls s ts) :
    (runSchedule s ts).nextDeadline = s.nextDeadline + ts.length * s.interval ∧
    (runSchedule s ts).slippedSlots = s.slippedSlots := by
  induction ts generalizing s with
  | nil =>
    simp [runSchedule]
  | cons t ts ih =>
    rcases h with ⟨ht, hrest⟩
    have hstep : (s.advance t).1 = { s with nextDeadline := s.nextDeadline + s.interval } := by
      unfold PacerSchedule.advance
      have hnot : ¬ (t > s.nextDeadline + s.interval) := by omega
      simp [hnot]
    simp only [runSchedule]
    have ⟨hdead, hslip⟩ := ih (s.advance t).1 hrest
    rw [hstep] at hdead hslip ⊢
    dsimp only at hdead hslip
    simp only [List.length_cons]
    constructor
    · rw [hdead, Nat.add_mul, Nat.one_mul]; omega
    · exact hslip

/-! ### Uncapped Gap-Log Accounting (`SPEC.md` §2.3) -/

structure GapRecord where
  seq   : Nat
  tNs   : Nat
  gapNs : Nat
  deriving DecidableEq, Repr

structure GapTracker where
  thresholdNs : Nat
  packetsSent : Nat
  prevTxNs    : Option Nat
  longGaps    : Nat
  maxGapNs    : Nat
  gapLog      : List GapRecord
  deriving DecidableEq, Repr

def GapTracker.init (thresholdNs : Nat) : GapTracker :=
  { thresholdNs
  , packetsSent := 0
  , prevTxNs := none
  , longGaps := 0
  , maxGapNs := 0
  , gapLog := [] }

/-- Mirrors the per-packet gap accounting in `pacer::run_pacer`. -/
def GapTracker.recordSend (g : GapTracker) (txNs : Nat) : GapTracker :=
  match g.prevTxNs with
  | none =>
    { g with packetsSent := g.packetsSent + 1, prevTxNs := some txNs }
  | some prev =>
    if txNs - prev > g.thresholdNs then
      { g with
        packetsSent := g.packetsSent + 1
        prevTxNs := some txNs
        longGaps := g.longGaps + 1
        maxGapNs := max g.maxGapNs (txNs - prev)
        gapLog := { seq := g.packetsSent, tNs := txNs, gapNs := txNs - prev } :: g.gapLog }
    else
      { g with
        packetsSent := g.packetsSent + 1
        prevTxNs := some txNs
        maxGapNs := max g.maxGapNs (txNs - prev) }

def GapTracker.recordAll (g : GapTracker) : List Nat → GapTracker
  | [] => g
  | t :: ts => (g.recordSend t).recordAll ts

/-- Core invariant preserved by every packet transmission. -/
structure GapInvariant (g : GapTracker) : Prop where
  log_matches_count : g.gapLog.length = g.longGaps
  long_gaps_bounded : g.longGaps ≤ g.packetsSent - 1
  sent_zero_no_prev : g.packetsSent = 0 → g.prevTxNs = none
  log_entries_valid : ∀ r ∈ g.gapLog, r.gapNs > g.thresholdNs ∧ r.gapNs ≤ g.maxGapNs

theorem GapTracker.init_invariant (thresholdNs : Nat) :
    GapInvariant (GapTracker.init thresholdNs) := by
  refine ⟨rfl, by simp [GapTracker.init], fun _ => rfl, by simp [GapTracker.init]⟩

theorem GapTracker.recordSend_preserves (g : GapTracker) (txNs : Nat)
    (hinv : GapInvariant g) :
    GapInvariant (g.recordSend txNs) := by
  unfold GapTracker.recordSend
  cases hprev : g.prevTxNs with
  | none =>
    dsimp only
    refine {
      log_matches_count := hinv.log_matches_count
      long_gaps_bounded := by dsimp only; have := hinv.long_gaps_bounded; omega
      sent_zero_no_prev := by dsimp only; intro h; omega
      log_entries_valid := hinv.log_entries_valid
    }
  | some prev =>
    dsimp only
    have hsent_pos : 0 < g.packetsSent := by
      cases hs : g.packetsSent with
      | zero =>
        have hnone := hinv.sent_zero_no_prev hs
        rw [hnone] at hprev; contradiction
      | succ _ => omega
    by_cases hgt : txNs - prev > g.thresholdNs
    · simp only [hgt, ↓reduceIte]
      refine {
        log_matches_count := by simp [hinv.log_matches_count]
        long_gaps_bounded := by dsimp only; have := hinv.long_gaps_bounded; omega
        sent_zero_no_prev := by dsimp only; intro h; omega
        log_entries_valid := by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hmem
          · exact ⟨hgt, Nat.le_max_right _ _⟩
          · have ⟨h1, h2⟩ := hinv.log_entries_valid r hmem
            exact ⟨h1, Nat.le_trans h2 (Nat.le_max_left _ _)⟩
      }
    · simp only [hgt, ↓reduceIte]
      refine {
        log_matches_count := hinv.log_matches_count
        long_gaps_bounded := by dsimp only; have := hinv.long_gaps_bounded; omega
        sent_zero_no_prev := by dsimp only; intro h; omega
        log_entries_valid := by
          intro r hr
          have ⟨h1, h2⟩ := hinv.log_entries_valid r hr
          exact ⟨h1, Nat.le_trans h2 (Nat.le_max_left _ _)⟩
      }

theorem GapTracker.recordAll_preserves (g : GapTracker) (ts : List Nat)
    (hinv : GapInvariant g) :
    GapInvariant (g.recordAll ts) := by
  induction ts generalizing g with
  | nil => exact hinv
  | cons t ts ih => exact ih (g.recordSend t) (g.recordSend_preserves t hinv)

/-- Main theorem (`SPEC.md` §2.3): for ANY trace of send timestamps (no entry cap),
    the number of logged gap records equals `longGaps` exactly, and `longGaps ≤ packetsSent - 1`. -/
theorem gapLog_uncapped_exact (thresholdNs : Nat) (ts : List Nat) :
    let final := (GapTracker.init thresholdNs).recordAll ts
    final.gapLog.length = final.longGaps ∧
    final.longGaps ≤ final.packetsSent - 1 ∧
    final.packetsSent = ts.length := by
  have hinv := (GapTracker.init thresholdNs).recordAll_preserves ts (GapTracker.init_invariant thresholdNs)
  have hsent : ∀ (g : GapTracker) (xs : List Nat),
      (g.recordAll xs).packetsSent = g.packetsSent + xs.length := by
    intro g xs
    induction xs generalizing g with
    | nil => simp [GapTracker.recordAll]
    | cons x xs ih =>
      simp only [GapTracker.recordAll, ih, List.length_cons]
      have h1 : (g.recordSend x).packetsSent = g.packetsSent + 1 := by
        unfold GapTracker.recordSend
        cases g.prevTxNs with
        | none => rfl
        | some prev => by_cases h : x - prev > g.thresholdNs <;> simp [h]
      omega
  refine ⟨hinv.log_matches_count, hinv.long_gaps_bounded, ?_⟩
  simpa [GapTracker.init] using hsent (GapTracker.init thresholdNs) ts

end Sprinkler.Pacer
