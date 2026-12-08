# `sprinkler` Agent Guide

`sprinkler` is a constant-cadence, one-way UDP packet pacer in pure synchronous Rust (Edition 2024, `std::thread` + `socket2` + `ratatui`) with a companion Lean 4 formal proof suite in `formal/`. See `SPEC.md` for the full specification.

## Architecture & Key Constraints

- **Pure synchronous threads — no async runtime:** Keep the hot TX loop in `src/pacer.rs` on a dedicated `std::thread` with hybrid sleep + spin, zero heap allocations per packet, lock-free `AtomicU64` stats (plus atomic `GapRing` for TUI sparklines), and no catch-up bursts on OS stalls.
- **Unconnected UDP sockets + DiffServ (`DSCP`):** `src/net.rs` binds an unconnected `UdpSocket` (`bind` + `send_to`, never `connect`) so unexpected ICMP `Port Unreachable` replies cannot cause `ECONNREFUSED` crashes. Default marking is `CS1` (`0x20`).
- **Safety guardrails are enforced before opening sockets:** Do not weaken the hard `200us` interval floor, `max_wire_kbps` ceiling, `ttl >= 8` requirement, `1..=1200` payload range (`>= 20` in `stamped` mode), or `allow_infinite = false` default. Never target external IPs you do not own during testing; use loopback (`127.0.0.1`).
- **Uncapped gap logging:** `gap_log_path` streams every long gap to disk with no fixed entry cap and asserts `logged_entries == summary.long_gaps` on shutdown.
- **Terminal UI hygiene:** The live `ratatui` dashboard (`src/tui.rs`) activates only on interactive TTYs when neither `--json` nor `--no-tui` is passed, uses a RAII `TerminalGuard` to always restore raw mode/alternate screen, and never blocks or locks the TX/RX threads. Styled CLI output (`src/ui.rs`) respects `NO_COLOR` and TTY detection.

## Repository Map

- `src/wire.rs` — 20-byte big-endian `SPRK` header encode/decode
- `src/duration.rs` — fractional duration parser (`2.5ms`, `1667us`, `2h`, `0s`)
- `src/config.rs` — TOML discovery, CLI override precedence, DSCP, wire bitrate math, validation
- `src/net.rs` — `socket2` unconnected UDP setup and `IP_TOS` / `IPV6_TCLASS` readback
- `src/pacer.rs` — `PacerSchedule` slip policy, atomic stats + `GapRing`, gap logger, dedicated TX loop
- `src/sink.rs` — synchronous `std::net::UdpSocket` test receiver and gap/loss/reorder stats
- `src/selftest.rs` — one-command loopback verification (`127.0.0.1:0`)
- `src/ui.rs` — ANSI-colored CLI output (TTY & `NO_COLOR` aware)
- `src/tui.rs` — live `ratatui` dashboards for `run` and `sink`
- `src/main.rs` — `clap` CLI (`run`, `check`, `sink`, `selftest`) and `ctrlc` signal handling
- `tests/e2e.rs` — loopback E2E, `IP_TOS` readback, uncapped gap log, cancellation, and two-process CLI tests
- `formal/SprinklerProofs/` — Lean 4 (`v4.36.0`) proofs mirroring `Wire`, `Config`, `Pacer`, and `Sink`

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
