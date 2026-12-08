# `sprinkler` Specification

**Status:** Draft v0.1  
**Language / Runtime:** Rust (Edition 2024, `rustc` ≥ 1.85), pure synchronous `std::thread` + `std::net::UdpSocket` + [`ratatui`](https://ratatui.rs/)  
**License:** MIT / Apache-2.0 (open source)

---

## 1. Overview & Motivation

`sprinkler` is a lightweight, constant-cadence, **one-way UDP packet pacer** written in Rust. It sends tiny, evenly spaced UDP datagrams at configurable sub-millisecond to multi-millisecond intervals (for example, `41 B` every `2.5 ms` ≈ `221 kbps`, or `1.667 ms` ≈ `331 kbps`) to an endpoint you control.

### Why it exists
- **Shared-medium upstream keepalive:** On shared-access networks (such as DOCSIS cable uplinks experiencing contention-request starvation or aggressive idle/power-save transitions), keeping a tiny, steady upstream trickle can prevent an idle transmit queue from repeatedly falling back into high-latency media acquisition.
- **Zero GC pauses & zero return traffic:** Unlike garbage-collected runtimes or echo-based tools (`ping`, `irtt`), `sprinkler` allocates zero heap memory in its send loop and transmits strictly **one-way UDP** so return/downstream traffic is untouched.
- **Built-in local verification:** Includes a synchronous UDP receiver (`sprinkler sink`) and one-command loopback verification (`sprinkler selftest`) so pacing precision, packet sizes, DSCP tagging, and gap statistics can be verified end-to-end locally before touching a real network.

### Non-goals
- **Not a load/stress generator or flood tool.** Hard safety guardrails cap packet rate and wire bitrate to prevent accidental abuse.
- **Not a two-way latency/RTT monitor.** One-way transmission only; use dedicated tools for two-way probing.

---

## 2. Architecture (Pure Synchronous Threads + Precision Pacer + `ratatui` TUI)

```text
                       ┌─────────────────────────────────────────────┐
  sprinkler.toml ─────►│          Main / UI Thread (sync)            │
  CLI overrides        │  • Config validation & DNS resolution       │
                       │  • SIGINT/SIGTERM handler (ctrlc)           │
                       │  • Live ratatui TUI (TTY) or stderr ticker  │
                       │  • Styled ANSI summaries / --json output    │
                       └──────────────┬───────────────▲──────────────┘
                                      │               │
                         Arc<AtomicBool>        Lock-free AtomicU64
                         (graceful shutdown)    + sparkline ring +
                                      │         uncapped gap log
                       ┌──────────────▼───────────────┴──────────────┐
                       │  Dedicated TX Thread (std::thread)          │
                       │  • Unconnected UdpSocket + DSCP (socket2)   │
                       │  • Monotonic Instant hybrid sleep + spin    │
                       │  • Zero allocations in hot send loop        │
                       │  • No catch-up bursting on OS slips         │
                       └──────────────────────┬──────────────────────┘
                                              │  one-way UDP (DSCP CS1)
                                              ▼
                       Owned target (e.g., cloud VM NSG-dropped port
                       or local `sprinkler sink` on 127.0.0.1)
```

### Why pure synchronous `std::thread` instead of an async runtime (`tokio`)?
Async timer wheels (such as Tokio's 1 ms tick wheel) quantize fractional intervals (e.g., `1.667 ms` or `2.5 ms`) into uneven bursts and interact with OS timer coalescing. Because `sprinkler` only manages 2–3 long-lived tasks (one TX loop, one optional UI/reporter or RX loop, one optional gap-log writer), pure synchronous `std::thread` + `std::net::UdpSocket` eliminates async runtime overhead and worker-thread contention while keeping the binary small and simple:

1. **Hybrid sleep + spin pacing:** For each scheduled `next_deadline: Instant`:
   - If `remaining > spin_lead`, sleep coarsely for `remaining - spin_lead` (`std::thread::sleep`).
   - Spin with `std::hint::spin_loop()` until `Instant::now() >= next_deadline`.
   - Platform defaults for `spin_lead = "auto"`:
     - **Linux:** `250 µs` (`CLOCK_MONOTONIC`, minimal coalescing)
     - **macOS:** `3500 µs` (prevents XNU coalescing overshoots on 1–20 ms sleeps)
     - **Windows:** `2000 µs`
   - **Auto clamping:** In `auto` mode, the platform default is clamped to `interval / 2` (`min(platform_auto, interval / 2)`) so short intervals (for example, `2.5 ms` or `1.667 ms` on macOS) never silently busy-spin 100% of a CPU core. Users who want pure-spin can pass an explicit `--spin-lead` equal to `interval`.
2. **Slip / drift policy (no catch-up bursts):**
   - Normal tick: `next_deadline += interval`.
   - If an OS scheduling pause causes `now > next_deadline + interval`, **do not** fire a catch-up burst of back-to-back packets. Instead, reset `next_deadline = now + interval` and record a missed/slipped slot.
3. **Uncapped long-gap accounting + stack histogram + UTC correlation:**
   - Every inter-write gap is recorded in a fixed-size, zero-heap-allocation microsecond histogram (`tx_gap_p50_us`, `tx_gap_p99_us`, `tx_gap_p999_us`, with `10 µs` resolution up to `5 ms`).
   - Every inter-write gap exceeding `long_gap_multiplier * interval` (default `2.0×`) increments `long_gaps`, updates `max_gap_ns`, and—when `gap_log_path` is set—streams `{ "seq": ..., "t_ns": ..., "unix_ns": ..., "utc": "2026-12-08T04:12:34.123456789Z", "gap_us": ..., "wake_overshoot_us": ..., "send_us": ... }` to disk on a background writer thread with **no fixed entry cap** (separating OS timer wake overruns from `send_to` syscall stalls). Wall-clock RFC 3339 UTC formatting runs strictly off the hot TX thread.
   - At run end, `RunSummary` records `started_at_utc`, `started_at_unix_ns`, `ended_at_utc`, `ended_at_unix_ns`, `long_gap_threshold_us`, `qos_elevated`, `tx_cpu_pct`, `max_wake_overshoot_us`, and `tx_gap_{p50,p99,p999}_us`. If `gap_log_path` was enabled, the writer flushes and returns an I/O error if `logged_entries != summary.long_gaps`.
4. **Unconnected UDP + DiffServ (`DSCP`) + opt-in `probe`:**
   - `sprinkler run` uses an **unconnected** `std::net::UdpSocket` (`bind` + `send_to`) so unexpected ICMP `Port Unreachable` responses cannot trigger `ECONNREFUSED` crashes.
   - Applies `DSCP` via `socket2` (`set_tos_v4` for IPv4, `set_tclass_v6` for IPv6) before sending, defaulting to **`CS1` (Bulk, `0x20`)** so router QoS/CAKE queues always prioritize interactive/game traffic ahead of `sprinkler`.
   - `sprinkler probe` is an opt-in pre-flight check using a **connected** UDP socket (1–20 tiny probes) so the OS surfaces ICMP `Port Unreachable` (`ECONNREFUSED`) or unexpected UDP echoes without needing `sudo tcpdump`.

---

## 3. Configuration (`sprinkler.toml`)

### Discovery & precedence
1. CLI flags (highest priority)
2. Explicit `--config <path>`
3. `./sprinkler.toml` in the current working directory
4. `$XDG_CONFIG_HOME/sprinkler/sprinkler.toml` (or platform config dir)

### Schema

```toml
[target]
# Required. Destination IP:port or hostname:port that you own/control.
# Recommended production target: an unused firewall/NSG-dropped UDP port on your own cloud VM.
address = "127.0.0.1:54321"
# Optional local bind address. Defaults to "0.0.0.0:0" (or "[::]:0" for IPv6 targets).
bind = "0.0.0.0:0"

[pacing]
# Target time between consecutive UDP writes ("us", "ms", "s").
interval = "2.5ms"
# UDP payload length in bytes (1..=1200; minimum 20 when payload_mode = "stamped").
payload_bytes = 41
# "stamped" writes a 20-byte magic+seq+tx_ns header (for sink/selftest) zero-padded to payload_bytes.
# "zero" writes all-zero bytes.
payload_mode = "stamped"
# Coarse-sleep lead before busy-spin: "auto" or an explicit duration (e.g. "250us", "3.5ms").
spin_lead = "auto"
# Safety auto-stop duration. Required unless allow_infinite = true and duration = "none".
duration = "2h"
allow_infinite = false

[network]
# DiffServ marking: "cs1" (Bulk, default), "le" (Lower Effort), "cs0" (Best Effort), or integer 0..=63.
dscp = "cs1"
# Optional IP TTL. Omit for OS default (typically 64). Values < 8 are rejected.
# ttl = 64

[safety]
# Guardrails against accidental misconfiguration.
min_interval = "500us"      # Hard floor: 2,000 pps max by default
max_wire_kbps = 1000.0      # Hard ceiling: 1 Mbps IP+UDP wire rate by default

[telemetry]
# Periodic stderr status line ("0s" disables periodic output; final summary always prints).
report_interval = "10s"
# Gap threshold multiplier: gaps > long_gap_multiplier * interval count as long write gaps.
long_gap_multiplier = 2.0
# Quality gate threshold used by `selftest` and `sink` (and optional `--strict` on `run`).
max_long_gap_pct = 1.0
# Optional JSONL file recording every long write gap (uncapped) + final summary line.
# gap_log_path = "sprinkler-gaps.jsonl"
```

### Validation rules (enforced before opening sockets or sending)
- `pacing.interval >= safety.min_interval` and `safety.min_interval >= 200us`.
- `pacing.payload_bytes` in `1..=1200`, and `>= 20` when `payload_mode == "stamped"`.
- Computed IP+UDP wire bitrate `<= safety.max_wire_kbps`, where:
  - `wire_bytes = payload_bytes + (20 for IPv4 | 40 for IPv6) + 8 (UDP)`
  - `wire_kbps = (wire_bytes * 8.0) / (interval_secs * 1000.0)`
- If `network.ttl` is set, `ttl >= 8` (blocks low-TTL tricks that hammer intermediate routers with ICMP Time Exceeded).
- `pacing.duration` must be finite and `> 0` unless `allow_infinite = true`.
- `pacing.spin_lead` (when explicit) must be `<= pacing.interval`.

---

## 4. Wire Format (`payload_mode = "stamped"`)

All multi-byte integers are **big-endian** (network byte order):

| Offset | Size | Field | Description |
|---|---:|---|---|
| `0..4` | 4 B | `magic` | ASCII `b"SPRK"` (`0x53 0x50 0x52 0x4B`) |
| `4..12` | 8 B | `seq` | Monotonic 0-based packet sequence number (`u64`) |
| `12..20` | 8 B | `tx_ns` | Sender monotonic nanoseconds since run start (`u64`) |
| `20..N` | `N-20` B | `pad` | Zero bytes up to `payload_bytes` |

This format lets `sprinkler sink` detect missing packets, out-of-order arrivals, wrong payload sizes, and both sender-side (`tx_ns` deltas) and receiver-side (`rx_ns` deltas) inter-packet gaps without wall-clock synchronization.

---

## 5. CLI Interface

### `sprinkler run`
Runs the one-way UDP pacer using `sprinkler.toml` (plus optional CLI overrides).
- `--config <PATH>`: path to `sprinkler.toml`
- Config overrides: `--target <ADDR>`, `--bind <ADDR>`, `--interval <DUR>`, `--payload-bytes <N>`, `--payload-mode <stamped|zero>`, `--spin-lead <auto|DUR>`, `--duration <DUR|none>`, `--allow-infinite`, `--dscp <VAL>`, `--ttl <8..=255>`, `--report-interval <DUR>`, `--long-gap-multiplier <F>`, `--max-long-gap-pct <F>`, `--gap-log <PATH>`
- `--dry-run`: validates config, resolves target address, prints exact `pps`, IP+UDP `kbps`, DSCP hex, and resolved `spin_lead`, then exits `0` without sending (combine with `--json` for machine-readable output).
- `--strict`: exits non-zero if `long_gap_pct > max_long_gap_pct` or `write_errors > 0`.
- `--json`: prints final run summary (or `--dry-run` config snapshot) as a single JSON object to `stdout` (progress lines always go to `stderr`).
- `--no-tui`: disables the interactive `ratatui` live dashboard even when attached to a TTY.

### `sprinkler check`
Validates `sprinkler.toml` (plus any CLI overrides), prints the resolved effective configuration and exact wire bitrate (pretty ANSI or `--json`), and exits `0` on valid config or `2` on validation error.

### `sprinkler probe`
Opt-in pre-flight target silence check before deploying against a remote discard port.
- Sends `--count` (default `3`, max `20`) datagrams spaced by `--spacing` (default `100ms`) over a **connected** UDP socket and waits `--wait` (default `300ms`) for delayed errors/replies.
- Fails (exit `1`) if ICMP `Port Unreachable` (`ECONNREFUSED`) or any unexpected UDP reply is observed; exits `0` when the target silently drops packets.
- Supports `--config`, `--target`, `--bind`, `--payload-bytes`, `--payload-mode`, `--dscp`, `--ttl`, and `--json`.

### `sprinkler sink`
Synchronous `std::net::UdpSocket` test receiver for local or LAN verification (with optional live `ratatui` dashboard on interactive TTYs). Uses bounded stack `GapHistogram`s (constant O(1) memory for multi-hour high-rate runs).
- `--bind <ADDR>` (default `127.0.0.1:54321`)
- `--duration <DUR>` (optional auto-stop; otherwise runs until `SIGINT`/`SIGTERM`)
- `--expect-interval <DUR>`, `--expect-bytes <N>`, `--expect-stamped`, `--long-gap-multiplier <F>`, `--max-long-gap-pct <F>`, `--max-loss-pct <F>`
- `--event-log <PATH>`: optional uncapped JSONL event log written on a background thread (flushed `≤ 1 s` when idle and immediately on `session_reset`) recording every `session_reset`, `missing_seq`, `late_recovery`, `rx_long_gap`, and `rx_burst` (≥3 consecutive packets compressed below `0.25 × expect_interval`, capturing `tx_span_us` vs. `burst_span_us`) with `unix_ns`, RFC 3339 `utc`, `seq`, `tx_ns`, `tx_gap_us`, and `rx_gap_us` (plus trailing `summary` line) for millisecond-aligned diagnosis separating late sends, bunched hold-and-release arrivals, and dropped packets.
- `--multi-session`: opt-in mode for long-lived multi-block sinks; when a fresh sender run starts (`seq == 0` after `hi >= 64` or `>= 2 s` idle, or `>= 2 s` idle with `seq < hi` and `tx_ns < last_tx_ns`), resets per-stream sequence tracking without counting the inter-block idle gap as `rx_long_gap` or flagging the new run as `out_of_order`, and emits a `session_reset` record to `--event-log`.
- `--json`: emit structured summary JSON (`started_at_utc`, `ended_at_utc`, `received`, `missing`, `out_of_order`, `size_mismatches`, `invalid_magic`, `session_resets`, `tx_gap_{p50,p99,p999,max}_us`, `rx_gap_{p50,p99,p999,max}_us`, `rx_long_gap_pct`, `event_log_entries`, `passed`).
- `--no-tui`: disables the interactive `ratatui` live dashboard.
- Exits `0` if all expectations pass, non-zero otherwise.

### `sprinkler selftest`
One-command, zero-network **end-to-end local verification**:
- Reads `sprinkler.toml` (if present, or uses built-in defaults), clones `[pacing]`, `[network]`, and `[telemetry]` while overriding `[target].address` to an ephemeral loopback `sprinkler sink` bound on `127.0.0.1:0` and `duration` to `--duration` (default `3s`). Supports `--interval`, `--payload-bytes`, `--spin-lead`, `--dscp`, and `--json`.
- Runs the dedicated TX pacer thread and loopback UDP sink thread concurrently.
- Asserts:
  1. `received > 0` and within expected count window for `duration / interval`
  2. `missing == 0`, `out_of_order == 0`, `size_mismatches == 0`, `invalid_magic == 0`, `write_errors == 0`
  3. Sender `long_gap_pct <= max_long_gap_pct` and receiver `rx_long_gap_pct <= max_long_gap_pct`
  4. DSCP socket option applied cleanly
  5. Clean shutdown within `200 ms` of `duration`
- Prints a concise human-readable (or `--json`) PASS/FAIL report and exits `0` on pass.

---

## 6. End-to-End Local Verification Plan

Every change must pass:

1. **Unit test suite (`cargo test --lib`):**
   - TOML parsing, defaults, CLI override precedence, `auto` `spin_lead` clamping to `interval / 2`, and every validation failure mode (rate floor, bitrate ceiling, `ttl < 8`, `payload_bytes < 20` in `stamped` mode, `allow_infinite = false` with `duration = "none"`).
   - Wire bitrate math for both IPv4 (`+28 B`) and IPv6 (`+48 B`).
   - Stamped wire header encode/decode round-trip.
   - Slip/catch-up logic verifying that a simulated OS stall resets `next_deadline` without bursting, plus stack `GapHistogram` percentiles and pure-`std` UTC RFC 3339 formatting.
2. **In-process loopback E2E tests (`cargo test --test e2e -- --test-threads=1`):**
   - Loads a real temp `sprinkler.toml` and runs full sender → loopback UDP → synchronous `sink` at both `2.5ms` (`400 pps`) and `1667us` (`600 pps`) for 2 seconds each; verifies `0` packet loss, `0` reorders, `0` invalid magic, exact `41 B` payloads, UTC window metadata, TX/RX `p50/p99/p999` stats, expected packet count, and `long_gap_pct <= 1.0%`.
   - Verifies `IP_TOS` (IPv4) and `IPV6_TCLASS` (IPv6) readback (`0x20` for `cs1`) on the bound UDP socket via `socket2`.
   - Verifies uncapped `gap_log_path` JSONL output matches `summary.long_gaps` exactly and carries `unix_ns` + RFC 3339 `utc` timestamps on every record.
   - Verifies early cancellation (`AtomicBool` / `SIGINT` path) terminates cleanly and flushes final summary.
   - Verifies `sprinkler probe` passes on a silent UDP socket and fails on closed (`ECONNREFUSED` / ICMP Port Unreachable) and echoing loopback sockets.
   - Verifies full CLI overrides (`check --json`) and `sink --expect-stamped` rejection of `zero`-mode payloads.
3. **Two-process CLI smoke test:**
   - Spawns compiled `sprinkler sink --bind 127.0.0.1:<port> --duration 4s --expect-interval 2.5ms --expect-bytes 41` and `sprinkler run --config <temp.toml> --duration 2s --strict` as separate OS processes and verifies both exit `0`.
   - Runs `sprinkler selftest --duration 3s` directly and verifies exit `0`.
4. **Formal verification (`./scripts/extract-aeneas.sh` + `cd formal && lake build`):**
   - `crates/sprinkler-core` (`#![no_std]`, zero dependencies) is extracted directly from Rust MIR into `formal/SprinklerCore/{Types,Funs}.lean` via Charon + Aeneas with zero external axioms.
   - Machine-checked Lean 4 proofs (`formal/SprinklerProofs/{Guardrails,Histogram,Pacer,Sink,Time,Wire}.lean`) verify big-endian header round-trip, DSCP encoding, guardrail panic-freedom and soundness, `auto` `spin_lead` clamping, no-catch-up-burst slip policy, `GapHistogram` bounds, `MissingWindow` capacity, `--multi-session` resets, `BurstTrackerCore::flush`, and UTC calendar ranges — with zero `sorry`s and zero custom axioms.

---

## 7. Dependencies (Minimal Crate Footprint)

- `socket2` (cross-platform DSCP `IP_TOS` / `IPV6_TCLASS` without hand-rolled `unsafe`)
- `ctrlc` (`termination` feature for `SIGINT`/`SIGTERM` graceful shutdown)
- `ratatui` + `crossterm` for live interactive terminal dashboards (`run` / `sink`)
- `clap` (`derive`) for CLI parsing
- `serde` (`derive`) + `toml` + `serde_json` for `sprinkler.toml` and JSON/JSONL telemetry
- Built-in duration parser (`crates/sprinkler-cli/src/duration.rs`) for fractional durations like `"2.5ms"`, `"1667us"`, `"2h"`

---

## 8. Deployment & Good-Citizenship Notes (for README)

- **Only target an IP/port you own or explicitly control.** A zero-server setup is an unused UDP port blocked by a cloud firewall/NSG (for example, Azure NSG default `DenyAllInBound` or `nftables drop`), verified once with `tcpdump icmp` to confirm zero ICMP `Port Unreachable` replies.
- **Avoid low-TTL dropping:** Never set small TTL values to drop packets inside an ISP’s network.
- **Keep `dscp = "cs1"`** so local router queues (CAKE / FQ-CoDel) always place interactive traffic ahead of `sprinkler`.
- **Linux hosts pace best:** On Linux, `sprinkler` achieves sub-50 µs pacing precision with minimal CPU; optional `chrt -f 50` (or `CAP_SYS_NICE`) further eliminates scheduling jitter under heavy system load.
