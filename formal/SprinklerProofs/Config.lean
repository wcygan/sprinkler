import Std.Tactic.BVDecide

/-!
# Configuration, DSCP, and Safety Guardrails Verification (`src/config.rs`)

Formalizes:
1. DiffServ (`Dscp`) 6-bit codepoint to 8-bit IPv4 `IP_TOS` / IPv6 `IPV6_TCLASS` encoding.
2. IPv4 (`+28 B`) and IPv6 (`+48 B`) wire packet overhead math.
3. All pre-socket safety validation rules from `SPEC.md` §3 and their soundness theorems.
-/

namespace Sprinkler.Config

abbrev hardMinIntervalNs : Nat := 200_000      -- 200 us
abbrev maxPayloadBytes   : Nat := 1200
abbrev minStampedBytes   : Nat := 20
abbrev minTtl            : Nat := 8
abbrev maxTtl            : Nat := 255

/-- Valid 6-bit DiffServ Code Point (`0..=63`). -/
structure Dscp where
  codepoint : UInt8
  valid : codepoint ≤ 63
  deriving DecidableEq, Repr

def Dscp.cs0 : Dscp := ⟨0, by decide⟩
def Dscp.le  : Dscp := ⟨1, by decide⟩
def Dscp.cs1 : Dscp := ⟨8, by decide⟩

/-- 8-bit IPv4 TOS / IPv6 TCLASS byte (`codepoint << 2`, ECN bits = 0). -/
def Dscp.tosByte (d : Dscp) : UInt8 := d.codepoint <<< 2

/-- Standard DiffServ TOS byte values match RFC 2474 / RFC 8622 and `SPEC.md`. -/
theorem dscp_standard_values :
    Dscp.cs1.tosByte = 0x20 ∧ Dscp.le.tosByte = 0x04 ∧ Dscp.cs0.tosByte = 0x00 := by
  decide

/-- DSCP encoding never sets the lower 2 ECN bits. -/
theorem dscp_tos_preserves_zero_ecn (d : Dscp) :
    (d.tosByte &&& 0x03) = 0 := by
  unfold Dscp.tosByte
  have h : d.codepoint ≤ 63 := d.valid
  bv_decide

/-- DSCP encoding is lossless / invertible on all valid codepoints `0..=63`. -/
theorem dscp_tos_roundtrip (d : Dscp) :
    (d.tosByte >>> 2) = d.codepoint := by
  unfold Dscp.tosByte
  have h : d.codepoint ≤ 63 := d.valid
  bv_decide

/-- DSCP encoding is injective on valid codepoints. -/
theorem dscp_tos_injective (a b : Dscp) (h : a.tosByte = b.tosByte) : a = b := by
  have hcp : a.codepoint = b.codepoint := by
    rw [← dscp_tos_roundtrip a, ← dscp_tos_roundtrip b, h]
  cases a; cases b; simp_all

inductive PayloadMode where
  | stamped
  | zero
  deriving DecidableEq, Repr

inductive SpinLeadSpec where
  | auto
  | explicit (ns : Nat)
  deriving DecidableEq, Repr

/-- Mirrors `SpinLeadSpec::resolved(self, interval)`:
    in `auto` mode, clamps the platform default to `interval / 2` so short intervals
    never silently busy-spin 100% of a CPU core. -/
def resolvedSpinLead (sp : SpinLeadSpec) (platformAutoNs intervalNs : Nat) : Nat :=
  match sp with
  | .auto => min platformAutoNs (intervalNs / 2)
  | .explicit d => d

/-- `auto` spin lead never exceeds half the packet interval. -/
theorem autoSpinLead_le_half_interval (platformAutoNs intervalNs : Nat) :
    resolvedSpinLead .auto platformAutoNs intervalNs ≤ intervalNs / 2 := by
  unfold resolvedSpinLead
  exact Nat.min_le_right _ _

/-- `auto` spin lead is strictly less than any positive interval (never silently pure-spins). -/
theorem autoSpinLead_never_pure_spin (platformAutoNs intervalNs : Nat)
    (hpos : 0 < intervalNs) :
    resolvedSpinLead .auto platformAutoNs intervalNs < intervalNs := by
  have h := autoSpinLead_le_half_interval platformAutoNs intervalNs
  omega

/-- Wire packet size in bytes: `payload + 28` (IPv4+UDP) or `payload + 48` (IPv6+UDP). -/
def wirePacketBytes (payloadBytes : Nat) (isIpv6 : Bool) : Nat :=
  payloadBytes + (if isIpv6 then 40 else 20) + 8

theorem wirePacketBytes_ipv4 (p : Nat) : wirePacketBytes p false = p + 28 := by
  simp [wirePacketBytes]

theorem wirePacketBytes_ipv6 (p : Nat) : wirePacketBytes p true = p + 48 := by
  simp [wirePacketBytes]

theorem wirePacketBytes_ipv6_overhead (p : Nat) :
    wirePacketBytes p true = wirePacketBytes p false + 20 := by
  simp [wirePacketBytes]

theorem wirePacketBytes_spec_examples :
    wirePacketBytes 41 false = 69 ∧ wirePacketBytes 41 true = 89 := by
  decide

/-- Parsed configuration candidate prior to safety validation. -/
structure CandidateConfig where
  isIpv6         : Bool
  intervalNs     : Nat
  payloadBytes   : Nat
  payloadMode    : PayloadMode
  spinLead       : SpinLeadSpec
  durationNs     : Option Nat
  allowInfinite  : Bool
  dscp           : Dscp
  ttl            : Option Nat
  minIntervalNs  : Nat
  /-- Wire bitrate ceiling in bits per second (e.g., 1000 kbps = 1_000_000 bps). -/
  maxWireBps     : Nat

/-- Exact integer wire-bitrate guardrail:
    `(wire_bytes * 8) / (interval_ns / 1e9) ≤ max_wire_bps`
    ⟺ `wire_bytes * 8 * 1_000_000_000 ≤ max_wire_bps * interval_ns`. -/
def wireRateWithinCap (payloadBytes : Nat) (isIpv6 : Bool) (intervalNs maxWireBps : Nat) : Prop :=
  wirePacketBytes payloadBytes isIpv6 * 8 * 1_000_000_000 ≤ maxWireBps * intervalNs

instance (p : Nat) (v6 : Bool) (iv cap : Nat) :
    Decidable (wireRateWithinCap p v6 iv cap) := by
  unfold wireRateWithinCap; infer_instance

/-- All safety invariants required by `SPEC.md` §3. -/
structure SafetyInvariants (c : CandidateConfig) : Prop where
  min_interval_hard_floor : hardMinIntervalNs ≤ c.minIntervalNs
  interval_above_min      : c.minIntervalNs ≤ c.intervalNs
  max_wire_bps_pos        : 0 < c.maxWireBps
  payload_pos             : 1 ≤ c.payloadBytes
  payload_max             : c.payloadBytes ≤ maxPayloadBytes
  stamped_min_payload     : c.payloadMode = .stamped → minStampedBytes ≤ c.payloadBytes
  wire_rate_capped        : wireRateWithinCap c.payloadBytes c.isIpv6 c.intervalNs c.maxWireBps
  spin_lead_bounded       : ∀ d, c.spinLead = .explicit d → d ≤ c.intervalNs
  duration_safe           : match c.durationNs with
                            | none => c.allowInfinite = true
                            | some d => 0 < d
  ttl_safe                : ∀ t, c.ttl = some t → minTtl ≤ t ∧ t ≤ maxTtl

def spinLeadInvalid (sp : SpinLeadSpec) (intervalNs : Nat) : Bool :=
  match sp with
  | .auto => false
  | .explicit d => decide (d > intervalNs)

def durationInvalid (dur : Option Nat) (allowInfinite : Bool) : Bool :=
  match dur with
  | none => !allowInfinite
  | some d => d == 0

def ttlInvalid (ttl : Option Nat) : Bool :=
  match ttl with
  | none => false
  | some t => decide (t < minTtl) || decide (t > maxTtl)

/-- Executable validator mirroring `config::resolve_and_validate`. -/
def validateConfig (c : CandidateConfig) : Except String CandidateConfig :=
  if c.minIntervalNs < hardMinIntervalNs then
    .error "min_interval below 200us hard floor"
  else if c.intervalNs < c.minIntervalNs then
    .error "interval below safety.min_interval"
  else if c.maxWireBps == 0 then
    .error "max_wire_bps must be > 0"
  else if c.payloadBytes == 0 || c.payloadBytes > maxPayloadBytes then
    .error "payload_bytes out of range 1..=1200"
  else if c.payloadMode == .stamped && c.payloadBytes < minStampedBytes then
    .error "payload_bytes < 20 in stamped mode"
  else if !(decide (wireRateWithinCap c.payloadBytes c.isIpv6 c.intervalNs c.maxWireBps)) then
    .error "computed wire bitrate exceeds max_wire_kbps"
  else if spinLeadInvalid c.spinLead c.intervalNs then
    .error "explicit spin_lead exceeds interval"
  else if durationInvalid c.durationNs c.allowInfinite then
    .error "invalid duration / allow_infinite"
  else if ttlInvalid c.ttl then
    .error "ttl out of range 8..=255"
  else
    .ok c

/-- Soundness: every configuration accepted by `validateConfig` satisfies all `SafetyInvariants`. -/
theorem validateConfig_sound (c cfg : CandidateConfig)
    (hok : validateConfig c = .ok cfg) :
    cfg = c ∧ SafetyInvariants c := by
  unfold validateConfig at hok
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  split at hok; · contradiction
  injection hok with heq
  subst heq
  refine ⟨rfl, ?_⟩
  rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine {
    min_interval_hard_floor := by omega
    interval_above_min := by omega
    max_wire_bps_pos := by
      simp only [beq_iff_eq] at h3; omega
    payload_pos := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h4; omega
    payload_max := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h4; omega
    stamped_min_payload := by
      intro hmode
      simp only [hmode, beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at h5
      omega
    wire_rate_capped := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h6
      exact Decidable.byContradiction h6
    spin_lead_bounded := by
      intro d hsp
      unfold spinLeadInvalid at h7
      rw [hsp] at h7
      simp only [decide_eq_true_eq] at h7
      omega
    duration_safe := by
      unfold durationInvalid at h8
      cases hd : c.durationNs with
      | none =>
        rw [hd] at h8
        cases ha : c.allowInfinite <;> simp_all
      | some d =>
        rw [hd] at h8
        simp only [beq_iff_eq] at h8
        omega
    ttl_safe := by
      intro t httl
      unfold ttlInvalid at h9
      rw [httl] at h9
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h9
      omega
  }

/-- Corollary: any validated config has a hard packet-rate ceiling of `<= 5,000 pps`
    (i.e. `intervalNs >= 200_000`). -/
theorem validated_hard_rate_cap (c cfg : CandidateConfig)
    (hok : validateConfig c = .ok cfg) :
    hardMinIntervalNs ≤ cfg.intervalNs := by
  have ⟨heq, hinv⟩ := validateConfig_sound c cfg hok
  rw [heq]
  exact Nat.le_trans hinv.min_interval_hard_floor hinv.interval_above_min

/-- Corollary: any validated config with default `500us` `min_interval` is capped at `<= 2,000 pps`. -/
theorem validated_default_2000pps_cap (c cfg : CandidateConfig)
    (hmin : c.minIntervalNs = 500_000)
    (hok : validateConfig c = .ok cfg) :
    500_000 ≤ cfg.intervalNs := by
  have ⟨heq, hinv⟩ := validateConfig_sound c cfg hok
  rw [heq, ← hmin]
  exact hinv.interval_above_min

/-- Spec example sanity check: `41 B` IPv4 at `2.5ms` (`2_500_000 ns`) is within `1000 kbps`. -/
theorem spec_default_within_1mbps :
    wireRateWithinCap 41 false 2_500_000 1_000_000 := by
  decide

/-- Spec example sanity check: `41 B` IPv4 at `1667us` (`1_667_000 ns`) is within `1000 kbps`. -/
theorem spec_600pps_within_1mbps :
    wireRateWithinCap 41 false 1_667_000 1_000_000 := by
  decide

/-- Resolved spin lead for ANY validated config (both `auto` and `explicit`)
    never exceeds `cfg.intervalNs`. -/
theorem resolvedSpinLead_le_interval (c cfg : CandidateConfig) (platformAutoNs : Nat)
    (hok : validateConfig c = .ok cfg) :
    resolvedSpinLead cfg.spinLead platformAutoNs cfg.intervalNs ≤ cfg.intervalNs := by
  have ⟨heq, hinv⟩ := validateConfig_sound c cfg hok
  rw [heq]
  cases hsp : c.spinLead with
  | auto =>
    have h := autoSpinLead_le_half_interval platformAutoNs c.intervalNs
    omega
  | explicit d =>
    unfold resolvedSpinLead
    exact hinv.spin_lead_bounded d hsp

/-- On macOS (`3_500_000 ns` base), `auto` spin lead clamps cleanly to `1_250_000 ns` at `2.5ms`
    and `833_500 ns` at `1667us`. -/
theorem macos_auto_spin_lead_clamped_examples :
    resolvedSpinLead .auto 3_500_000 2_500_000 = 1_250_000 ∧
    resolvedSpinLead .auto 3_500_000 1_667_000 = 833_500 := by
  decide

end Sprinkler.Config
