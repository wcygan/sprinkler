# `sprinkler` Agent Guide

`sprinkler` is a constant-cadence, one-way UDP packet pacer in pure synchronous Rust (Edition 2024, `std::thread` + `socket2` + `ratatui`) with a companion Lean 4 formal proof suite in `formal/`. See `SPEC.md` for the full specification.

## Architecture & Key Constraints

- **Pure synchronous threads — no async runtime:** Keep the hot TX loop in `src/pacer.rs` on a dedicated `std::thread` with hybrid sleep + spin (`auto` clamped to `interval / 2` so short intervals never silently pure-spin a CPU core), zero heap allocations per packet, stack `GapHistogram` (`p50`/`p99`/`p999`), lock-free `AtomicU64` stats (plus atomic `GapRing` for TUI sparklines), and no catch-up bursts on OS stalls.
- **Unconnected UDP sockets + DiffServ (`DSCP`) + opt-in `probe`:** `src/net.rs` binds an unconnected `UdpSocket` (`bind` + `send_to`, never `connect`) for `run` so unexpected ICMP `Port Unreachable` replies cannot cause `ECONNREFUSED` crashes. Default marking is `CS1` (`0x20`). `src/probe.rs` (`sprinkler probe`) intentionally uses a connected socket for 1–20 pre-flight probes to surface ICMP `Port Unreachable` or unexpected UDP echoes.
- **Safety guardrails are enforced before opening sockets:** Do not weaken the hard `200us` interval floor, `max_wire_kbps` ceiling, `ttl >= 8` requirement, `1..=1200` payload range (`>= 20` in `stamped` mode), or `allow_infinite = false` default. Never target external IPs you do not own during testing; use loopback (`127.0.0.1`).
- **Uncapped gap logging + UTC correlation:** `gap_log_path` streams every long gap to disk off the hot TX thread with `unix_ns` + RFC 3339 `utc` timestamps (pure `std` in `src/time.rs`), no fixed entry cap, and returns an I/O error on shutdown if `logged_entries != summary.long_gaps`.
- **Terminal UI hygiene:** The live `ratatui` dashboard (`src/tui.rs`) activates only on interactive TTYs when neither `--json` nor `--no-tui` is passed, uses a RAII `TerminalGuard` to always restore raw mode/alternate screen, and never blocks or locks the TX/RX threads. Styled CLI output (`src/ui.rs`) respects `NO_COLOR` and TTY detection.

## Repository Map

- `src/wire.rs` — 20-byte big-endian `SPRK` header encode/decode
- `src/time.rs` — pure-`std` Unix nanosecond clock + RFC 3339 UTC formatter (zero external crates)
- `src/duration.rs` — fractional duration parser (`2.5ms`, `1667us`, `2h`, `0s`)
- `src/config.rs` — TOML discovery, CLI override precedence, DSCP, `auto` `spin_lead` clamping, wire bitrate math, validation
- `src/net.rs` — `socket2` unconnected UDP setup and `IP_TOS` / `IPV6_TCLASS` readback
- `src/pacer.rs` — `PacerSchedule` slip policy, zero-alloc `GapHistogram`, atomic stats + `GapRing`, gap logger, dedicated TX loop
- `src/probe.rs` — opt-in connected-UDP pre-flight check (`sprinkler probe`) for ICMP `Port Unreachable` / echo detection
- `src/sink.rs` — synchronous `std::net::UdpSocket` test receiver with bounded-memory `GapHistogram`s, UTC window metadata, and optional uncapped `--event-log` JSONL (`missing_seq`, `late_recovery`, `rx_long_gap`, `rx_burst`)
- `src/qos.rs` — best-effort macOS `QOS_CLASS_USER_INTERACTIVE` thread QoS hint (unprivileged, prevents headless SSH/`launchd` timer coalescing)
- `src/selftest.rs` — one-command loopback verification (`127.0.0.1:0`)
- `src/ui.rs` — ANSI-colored CLI output (TTY & `NO_COLOR` aware)
- `src/tui.rs` — live `ratatui` dashboards for `run` and `sink`
- `src/main.rs` — `clap` CLI (`run`, `check`, `probe`, `sink`, `selftest`) and `ctrlc` signal handling
- `tests/e2e.rs` — loopback E2E, `IP_TOS` readback, uncapped gap log, cancellation, and two-process CLI tests
- `formal/SprinklerProofs/` — Lean 4 (`v4.36.0`) proofs mirroring `Wire`, `Config`, `Pacer`, and `Sink`
- `tools/correlate.py` — zero-dependency UTC correlation helper separating host TX pauses, path drops (`missing_seq`), and zero-loss holds (`rx_long_gap` + `rx_burst`) against optional external stall logs

## Keeping Lean Proofs in Sync

When changing pure logic in `src/wire.rs`, `src/config.rs`, `src/pacer.rs`, or `src/sink.rs`, update the corresponding Lean model and theorems in `formal/SprinklerProofs/` so the proofs remain a faithful 1:1 model with zero `sorry`s and no custom axioms.

## Verification

Run before finishing changes:

```bash
cargo test --lib
cargo test --test e2e -- --test-threads=1
cargo clippy --all-targets -- -D warnings
cargo build --release && ./target/release/sprinkler selftest --duration 3s
```

Run `tests/e2e.rs` with `--test-threads=1` so parallel loopback pacing tests do not contend for CPU and trip the `1.0%` long-gap budget.

If anything under `formal/` or the verified core logic changed:

```bash
cd formal && lake build
```
