# `sprinkler` Agent Guide

`sprinkler` is a constant-cadence, one-way UDP packet pacer in pure synchronous Rust (Edition 2024, `std::thread` + `socket2` + `ratatui`), structured as a two-crate workspace with a `#![no_std]` functional core extracted to Lean 4 via Charon + Aeneas and verified in `formal/`. See `SPEC.md` for the full specification.

## Architecture & Key Constraints

- **Verified Functional Core + Thin Imperative Shell:**
  - `crates/sprinkler-core` (`#![no_std]`, zero dependencies, no closures/iterators/allocations in MIR): contains all pure logic (`wire`, `guardrails`, `pacer`, `histogram`, `sink`, `time`) extracted directly to `formal/SprinklerCore/` via Charon + Aeneas with zero external axioms.
  - `crates/sprinkler-cli` (package `sprinkler`): thin imperative shell for CLI parsing, TOML loading, sockets, OS threads, QoS, JSONL logging, and `ratatui` TUI.
- **Pure synchronous threads — no async runtime:** Keep the hot TX loop in `crates/sprinkler-cli/src/pacer.rs` on a dedicated `std::thread` with hybrid sleep + spin (`auto` clamped to `interval / 2`), zero heap allocations per packet, stack `GapHistogram` (`p50`/`p99`/`p999`), lock-free `AtomicU64` stats (plus atomic `GapRing` for TUI sparklines), and no catch-up bursts on OS stalls.
- **Unconnected UDP sockets + DiffServ (`DSCP`) + opt-in `probe`:** `crates/sprinkler-cli/src/net.rs` binds an unconnected `UdpSocket` (`bind` + `send_to`, never `connect`) for `run`. Default marking is `CS1` (`0x20`). `crates/sprinkler-cli/src/probe.rs` (`sprinkler probe`) intentionally uses a connected socket for 1–20 pre-flight probes.
- **Safety guardrails are enforced before opening sockets:** Do not weaken the hard `200us` interval floor, `max_wire_kbps` ceiling, `ttl >= 8` requirement, `1..=1200` payload range (`>= 20` in `stamped` mode), or `allow_infinite = false` default. Never target external IPs you do not own during testing; use loopback (`127.0.0.1`).
- **Uncapped gap logging + UTC correlation:** `gap_log_path` streams every long gap to disk off the hot TX thread with `unix_ns` + RFC 3339 `utc` timestamps (backed by `sprinkler_core::time`), no fixed entry cap, and returns an I/O error on shutdown if `logged_entries != summary.long_gaps`.
- **Terminal UI hygiene:** The live `ratatui` dashboard (`crates/sprinkler-cli/src/tui.rs`) activates only on interactive TTYs when neither `--json` nor `--no-tui` is passed, uses a RAII `TerminalGuard`, and never blocks or locks TX/RX threads.

## Repository Map

- `crates/sprinkler-core/src/` — `#![no_std]` zero-dependency verified core (`wire.rs`, `guardrails.rs`, `pacer.rs`, `histogram.rs`, `sink.rs`, `time.rs`)
- `crates/sprinkler-cli/src/` — thin imperative shell (`main.rs`, `config.rs`, `duration.rs`, `net.rs`, `pacer.rs`, `probe.rs`, `qos.rs`, `selftest.rs`, `sink.rs`, `time.rs`, `tui.rs`, `ui.rs`, `wire.rs`)
- `crates/sprinkler-cli/tests/e2e.rs` — loopback E2E, `IP_TOS` readback, uncapped gap log, cancellation, and two-process CLI tests
- `scripts/extract-aeneas.sh` — runs Charon + Aeneas on `crates/sprinkler-core` to regenerate `formal/SprinklerCore/{Types,Funs}.lean`
- `formal/SprinklerCore/` — Aeneas-generated Lean 4 (`v4.36.0`) translation of `crates/sprinkler-core` (0 external axioms)
- `formal/SprinklerProofs/` — Lean 4 proofs (`Guardrails`, `Histogram`, `Pacer`, `Sink`, `Time`, `Wire`) verified directly against `SprinklerCore` (0 `sorry`s, 0 custom axioms)
- `flake.nix` — portable `nix develop` (Rust + `elan`/`lake` + `sprinkler-fetch-aeneas`), `nix develop .#aeneas` (source-built pinned Charon + Aeneas), and `nix build`
- `tools/correlate.py` — zero-dependency UTC correlation helper for TX gap logs and RX event logs

## Keeping Aeneas Extraction & Lean Proofs in Sync

Whenever you modify `crates/sprinkler-core/`:

1. Keep `crates/sprinkler-core` `#![no_std]`, zero-dependency, and free of closures/iterators/heap allocations so Charon + Aeneas extraction stays zero-axiom.
2. Re-run `./scripts/extract-aeneas.sh` to regenerate `formal/SprinklerCore/{Types,Funs}.lean`.
3. Update `formal/SprinklerProofs/` as needed and verify `(cd formal && lake build)` succeeds with zero errors, zero warnings, and zero `sorry`s.

## Verification

Run before finishing changes (either natively or inside `nix develop`):

```bash
cargo fmt --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace -- --test-threads=1
cargo build --release && ./target/release/sprinkler selftest --duration 3s
(cd formal && lake build)
```

Run tests with `--test-threads=1` so parallel loopback pacing tests do not contend for CPU and trip the `1.0%` long-gap budget.
