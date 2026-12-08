import SprinklerProofs.Wire
import SprinklerProofs.Config

/-!
# Synchronous Sink Sequence, Loss, Reorder, and End-to-End Verification (`src/sink.rs`)

Formalizes:
1. Sequence-number tracking (`received`, `missing`, `outOfOrder`, `invalidMagic`, `highestSeq`, `missingSeqs`).
2. Zero-loss / zero-reorder theorem for consecutive in-order streams.
3. Late-packet recovery conservation law (`received + missing` preserved when a missing packet arrives out of order).
4. End-to-end stamped packet pipeline theorem combining `Config`, `Wire`, and `Sink` (including `invalidMagic` accounting).
-/

namespace Sprinkler.Sink

structure SinkState where
  received     : Nat
  missing      : Nat
  outOfOrder   : Nat
  invalidMagic : Nat
  highestSeq   : Option Nat
  missingSeqs  : List Nat
  deriving DecidableEq, Repr

def SinkState.init : SinkState :=
  { received := 0, missing := 0, outOfOrder := 0, invalidMagic := 0, highestSeq := none, missingSeqs := [] }

/-- Mirrors the stamped-packet sequence accounting in `sink::run_sink_on_socket`. -/
def SinkState.onSeq (st : SinkState) (seq : Nat) : SinkState :=
  match st.highestSeq with
  | none =>
    { st with
      received := st.received + 1
      highestSeq := some seq }
  | some hi =>
    if seq == hi + 1 then
      { st with
        received := st.received + 1
        highestSeq := some seq }
    else if seq > hi + 1 then
      let gap := seq - hi - 1
      let added := (List.range gap).map (fun k => hi + 1 + k)
      { st with
        received := st.received + 1
        missing := st.missing + gap
        highestSeq := some seq
        missingSeqs := added ++ st.missingSeqs }
    else
      if seq ∈ st.missingSeqs then
        { st with
          received := st.received + 1
          outOfOrder := st.outOfOrder + 1
          missing := st.missing - 1
          missingSeqs := st.missingSeqs.erase seq }
      else
        { st with
          received := st.received + 1
          outOfOrder := st.outOfOrder + 1 }

def SinkState.onSeqs (st : SinkState) : List Nat → SinkState
  | [] => st
  | s :: ss => (st.onSeq s).onSeqs ss

/-- Generate `n` consecutive sequence numbers starting at `start`: `[start, start+1, ..., start+n-1]`. -/
def consecutiveSeqs (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: consecutiveSeqs (start + 1) n

/-- Helper: feeding `n` consecutive sequence numbers starting at `hi + 1` into a state
    whose `highestSeq = some hi` adds `n` to `received` with zero loss and zero reorders. -/
theorem onSeqs_consecutive_from (st : SinkState) (hi n : Nat)
    (hhi : st.highestSeq = some hi) :
    let fin := st.onSeqs (consecutiveSeqs (hi + 1) n)
    fin.received = st.received + n ∧
    fin.missing = st.missing ∧
    fin.outOfOrder = st.outOfOrder ∧
    fin.highestSeq = some (hi + n) := by
  induction n generalizing st hi with
  | zero =>
    simp [consecutiveSeqs, SinkState.onSeqs, hhi]
  | succ k ih =>
    simp only [consecutiveSeqs, SinkState.onSeqs]
    have hstep : st.onSeq (hi + 1) =
        { st with received := st.received + 1, highestSeq := some (hi + 1) } := by
      unfold SinkState.onSeq
      rw [hhi]
      simp
    rw [hstep]
    have hsub := ih { st with received := st.received + 1, highestSeq := some (hi + 1) } (hi + 1) rfl
    dsimp only at hsub
    refine ⟨by omega, hsub.2.1, hsub.2.2.1, ?_⟩
    rw [hsub.2.2.2]
    congr 1
    omega

/-- In-order zero-loss / zero-reorder theorem:
    feeding `n + 1` consecutive packets `[start, ..., start + n]` into a fresh sink yields
    `received = n + 1`, `missing = 0`, `outOfOrder = 0`, and `highestSeq = some (start + n)`. -/
theorem sink_inorder_stream (start n : Nat) :
    let fin := SinkState.init.onSeqs (consecutiveSeqs start (n + 1))
    fin.received = n + 1 ∧
    fin.missing = 0 ∧
    fin.outOfOrder = 0 ∧
    fin.highestSeq = some (start + n) := by
  simp only [consecutiveSeqs, SinkState.onSeqs]
  have hfirst : SinkState.init.onSeq start =
      { received := 1, missing := 0, outOfOrder := 0, invalidMagic := 0, highestSeq := some start, missingSeqs := [] } := by
    rfl
  rw [hfirst]
  have hrest := onSeqs_consecutive_from
    { received := 1, missing := 0, outOfOrder := 0, invalidMagic := 0, highestSeq := some start, missingSeqs := [] }
    start n rfl
  dsimp only at hrest
  refine ⟨by omega, hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩

/-- Late-packet recovery conservation law:
    when a previously skipped sequence number `s` arrives out of order (`s ≤ hi`, `s ∈ missingSeqs`),
    `outOfOrder` increments by 1, `missing` decrements by 1, and `received + missing` is conserved. -/
theorem sink_late_packet_conservation (st : SinkState) (hi seq : Nat)
    (hhi : st.highestSeq = some hi)
    (hle : seq ≤ hi)
    (hmem : seq ∈ st.missingSeqs)
    (hmiss_pos : 0 < st.missing) :
    let st' := st.onSeq seq
    st'.received = st.received + 1 ∧
    st'.outOfOrder = st.outOfOrder + 1 ∧
    st'.missing = st.missing - 1 ∧
    st'.received + st'.missing = st.received + st.missing := by
  unfold SinkState.onSeq
  rw [hhi]
  have hneq : (seq == hi + 1) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hngt : ¬ (seq > hi + 1) := by omega
  simp only [hneq, Bool.false_eq_true, ↓reduceIte, hngt, hmem, true_and]
  omega

/-- Gap-skip conservation law:
    when a packet arrives after a gap (`seq > hi + 1`), `received + missing` increases
    by exactly `seq - hi` (1 received + `seq - hi - 1` newly missing). -/
theorem sink_gap_skip_accounting (st : SinkState) (hi seq : Nat)
    (hhi : st.highestSeq = some hi)
    (hgap : seq > hi + 1) :
    let st' := st.onSeq seq
    st'.received = st.received + 1 ∧
    st'.missing = st.missing + (seq - hi - 1) ∧
    st'.received + st'.missing = st.received + st.missing + (seq - hi) ∧
    st'.highestSeq = some seq := by
  unfold SinkState.onSeq
  rw [hhi]
  have hneq : (seq == hi + 1) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp only [hneq, Bool.false_eq_true, ↓reduceIte, hgap, true_and, and_true]
  omega

/-! ### End-to-End Pipeline Theorem (`Config` + `Wire` + `Sink`) -/

/-- Process a raw UDP payload through `Wire.decodeStamped` and feed valid headers into `SinkState`,
    mirroring `sink::run_sink_on_socket_with_stats` (`invalid_magic` increments on invalid headers). -/
def processDatagram (st : SinkState) (payload : Array UInt8) : SinkState :=
  match Sprinkler.Wire.decodeStamped payload with
  | some hdr => st.onSeq hdr.seq.toNat
  | none     => { st with received := st.received + 1, invalidMagic := st.invalidMagic + 1 }

/-- Invalid stamped payloads always increment `invalidMagic` (enforced by `--expect-stamped` / `selftest`). -/
theorem processDatagram_invalid_increments_magic (st : SinkState) (payload : Array UInt8)
    (hnone : Sprinkler.Wire.decodeStamped payload = none) :
    (processDatagram st payload).invalidMagic = st.invalidMagic + 1 ∧
    (processDatagram st payload).received = st.received + 1 := by
  unfold processDatagram
  rw [hnone]
  exact ⟨rfl, rfl⟩

/-- End-to-end single-packet theorem: for any validated stamped configuration,
    encoding a packet with `Wire.encodeStamped` produces a datagram of exact length `cfg.payloadBytes`
    whose decoding always succeeds, increments `invalidMagic` by 0, and feeds `seq` cleanly into `SinkState`. -/
theorem validated_stamped_datagram_roundtrip
    (c cfg : Sprinkler.Config.CandidateConfig)
    (hok : Sprinkler.Config.validateConfig c = .ok cfg)
    (hmode : cfg.payloadMode = .stamped)
    (seq txNs : UInt64) :
    let buf := Array.replicate cfg.payloadBytes (0 : UInt8)
    let pkt := Sprinkler.Wire.encodeStamped buf seq txNs
    pkt.size = cfg.payloadBytes ∧
    Sprinkler.Wire.decodeStamped pkt = some { seq, txNs } ∧
    processDatagram SinkState.init pkt = SinkState.init.onSeq seq.toNat ∧
    (processDatagram SinkState.init pkt).invalidMagic = 0 := by
  have ⟨heq, hinv⟩ := Sprinkler.Config.validateConfig_sound c cfg hok
  subst heq
  have hlen : 20 ≤ cfg.payloadBytes := hinv.stamped_min_payload hmode
  have hbuf : 20 ≤ (Array.replicate cfg.payloadBytes (0 : UInt8)).size := by
    simpa using hlen
  have hsz : (Sprinkler.Wire.encodeStamped (Array.replicate cfg.payloadBytes (0 : UInt8)) seq txNs).size =
      cfg.payloadBytes := by
    simp [Sprinkler.Wire.encodeStamped_size]
  have hdec := Sprinkler.Wire.decode_encode_roundtrip
    (Array.replicate cfg.payloadBytes (0 : UInt8)) seq txNs hbuf
  refine ⟨hsz, hdec, ?_, ?_⟩
  · unfold processDatagram; rw [hdec]
  · unfold processDatagram; rw [hdec]; rfl

end Sprinkler.Sink
