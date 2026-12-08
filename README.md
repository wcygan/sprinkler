# `sprinkler`

A lightweight, constant-cadence, **one-way UDP packet pacer** written in pure synchronous Rust (`std::thread` + `socket2` + `ratatui`).

## Quickstart

```bash
# Build
cargo build --release

# One-command local loopback verification (no network required)
sprinkler selftest --duration 3s

# Validate configuration and inspect exact wire bitrate / DSCP / spin_lead
cp sprinkler.example.toml sprinkler.toml
sprinkler check --config sprinkler.toml

# Dry-run without sending
sprinkler run --config sprinkler.toml --dry-run

# Run against a local test receiver in another terminal (live ratatui TUI on TTYs)
sprinkler sink --bind 127.0.0.1:54321 --expect-interval 2.5ms --expect-bytes 41
sprinkler run --config sprinkler.toml --duration 10s --strict
```

## Subcommands

- `sprinkler run`: Runs the one-way UDP pacer using `sprinkler.toml` (plus full CLI overrides `--target`, `--bind`, `--interval`, `--payload-bytes`, `--payload-mode`, `--spin-lead`, `--duration`, `--allow-infinite`, `--dscp`, `--ttl`, `--report-interval`, `--long-gap-multiplier`, `--max-long-gap-pct`, `--gap-log`, `--dry-run`, `--strict`, `--json`, `--no-tui`). Opens a live `ratatui` dashboard with a gap-jitter sparkline on interactive TTYs, tracks zero-alloc TX gap percentiles (`p50`/`p99`/`p999`), and stamps UTC RFC 3339 timestamps on run summaries and uncapped JSONL gap logs.
- `sprinkler check`: Validates `sprinkler.toml` (plus any CLI overrides) and prints the resolved effective configuration and exact IP+UDP wire bitrate (`--json` supported). Exits `0` on valid config, `2` on validation error.
- `sprinkler probe`: Opt-in pre-flight check using a connected UDP socket (`--count`, `--spacing`, `--wait`, `--json`) to confirm a remote discard port silently drops packets without returning ICMP `Port Unreachable` (`ECONNREFUSED`) or unexpected UDP replies — no `sudo tcpdump` required.
- `sprinkler sink`: Synchronous UDP receiver for local, LAN, or owned-VM verification (`--bind`, `--duration`, `--expect-interval`, `--expect-bytes`, `--expect-stamped`, `--long-gap-multiplier`, `--max-long-gap-pct`, `--max-loss-pct`, `--event-log`, `--multi-session`, `--json`, `--no-tui`). Uses bounded-memory `GapHistogram`s and optional uncapped UTC JSONL event logging (`session_reset`, `missing_seq`, `late_recovery`, `rx_long_gap`, `rx_burst`, flushed every `≤ 1 s` when idle).
- `sprinkler selftest`: Runs the TX pacer and UDP sink concurrently on `127.0.0.1:0`, asserting packet count, zero loss/reorders/size mismatches/invalid magic, sender & receiver gap budgets, DSCP socket readback, and clean shutdown within 200 ms.

## Formal Proofs

Core pure logic (`wire`, `config`, `pacer`, `sink`) has a companion Lean 4 proof suite under `formal/` verifying stamped header round-trip, DSCP encoding, safety guardrails, `auto` `spin_lead` clamping (never silently pure-spinning), no-catch-up-burst slip handling, uncapped gap-log exactness, and sink sequence/recovery accounting (`cd formal && lake build`).

## Deployment & Good-Citizenship Notes

- **Only target an IP/port you own or explicitly control.** A zero-server setup is an unused UDP port blocked by a cloud firewall/NSG (for example, Azure NSG default `DenyAllInBound` or `nftables drop`), verified once with `sprinkler probe --config sprinkler.toml` to confirm zero ICMP `Port Unreachable` replies.
- **Avoid low-TTL dropping:** Never set small TTL values to drop packets inside an ISP's network (`ttl < 8` is rejected by configuration validation).
- **Keep `dscp = "cs1"`** so local router queues (CAKE / FQ-CoDel) always place interactive traffic ahead of `sprinkler`.
- **macOS timer-coalescing protection:** On macOS, `sprinkler` requests `QOS_CLASS_USER_INTERACTIVE` (`src/qos.rs`, unprivileged `<pthread/qos.h>` API) on the TX/RX thread so headless SSH or `launchd` sessions are not demoted into background timer-coalescing buckets (`--spin-lead 500us` achieves ~`12%` CPU at `1667us` and ~`1.3%` CPU at `2.5ms` with zero long gaps).
- **Linux hosts pace best:** On Linux, `sprinkler` achieves sub-50 µs pacing precision with minimal CPU; optional `chrt -f 50` (or `CAP_SYS_NICE`) further eliminates scheduling jitter under heavy system load.
- **Post-run event correlation:** Use `python3 tools/correlate.py --gap-log tx.jsonl --event-log rx.jsonl [--stalls stalls.csv]` (zero external dependencies) to classify events into host TX pauses, path drops (`missing_seq`), and zero-loss network holds (`rx_long_gap` + `rx_burst`).

## License

Dual-licensed under MIT or Apache-2.0.
