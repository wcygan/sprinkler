# `sprinkler`

A lightweight, constant-cadence, **one-way UDP packet pacer** written in pure synchronous Rust (`std::thread` + `socket2` + `ratatui`), with companion [Lean 4](formal/) formal proofs for its core configuration, wire-encoding, pacing, and sink invariants.

Built for precision network latency diagnostics, DOCSIS/MAC grant-continuity testing, and reproducible one-way UDP pacing without async runtime jitter, hot-loop heap allocations, or return-path echo traffic.

![sprinkler live terminal dashboard](docs/tui-preview.png)

## Highlights

- **Pure synchronous pacing, zero hot-loop allocations:** Runs on a dedicated OS thread with sleep + bounded spin-wait (`spin_lead = "auto"` is clamped to `≤ interval / 2`, so it never silently pure-spins a core) and stack-allocated `GapHistogram` percentiles (`p50` / `p99` / `p99.9`).
- **Strictly one-way UDP + `DSCP CS1` bulk marking:** Never echoes traffic back toward the sender, verifies `IP_TOS` / `IPV6_TCLASS` socket readback, and defaults to `DSCP CS1` (`0x20`) so router queues (CAKE / FQ-CoDel) always prioritize interactive traffic ahead of `sprinkler`.
- **Live `ratatui` TUI + uncapped UTC JSONL logs:** Renders a real-time dashboard on interactive TTYs (throughput, long-gap budget, health, and gap-jitter sparkline), or emits machine-readable `--json` summaries and uncapped UTC RFC 3339 `--gap-log` / `--event-log` streams (`wake_overshoot_us`, `send_us`, `missing_seq`, `late_recovery`, `rx_long_gap`, `rx_burst`, `session_reset`).
- **Unprivileged macOS QoS elevation & per-thread CPU telemetry:** Automatically requests `QOS_CLASS_USER_INTERACTIVE` (`src/qos.rs`) on macOS so headless SSH or `launchd` sessions avoid background timer coalescing, and reports exact per-thread `tx_cpu_pct` / `rx_cpu_pct` via `CLOCK_THREAD_CPUTIME_ID`.
- **Fail-closed safety guardrails:** Rejects intervals `< 200us`, wire bitrates above `max_wire_kbps`, `ttl < 8`, invalid payload lengths, and accidental infinite runs (`allow_infinite = false` by default) before opening any socket.

## Quickstart

```bash
# Build release binary
cargo build --release

# One-command local loopback verification (no network required)
sprinkler selftest --duration 3s

# Validate configuration and inspect exact wire bitrate, DSCP, and spin_lead
cp sprinkler.example.toml sprinkler.toml
sprinkler check --config sprinkler.toml

# Dry-run without sending packets
sprinkler run --config sprinkler.toml --dry-run

# Run against a local test sink in a second terminal (opens live ratatui TUI on TTYs)
sprinkler sink --bind 127.0.0.1:54321 --expect-interval 2.5ms --expect-bytes 41
sprinkler run --target 127.0.0.1:54321 --interval 2.5ms --dscp cs1 --duration 10s --strict
```

## Subcommands

| Subcommand | Purpose | Key Flags |
| --- | --- | --- |
| `sprinkler run` | Sends constant-cadence one-way UDP packets with live TUI or headless JSON summary | `--config`, `--target`, `--bind`, `--interval`, `--payload-bytes`, `--payload-mode`, `--spin-lead`, `--duration`, `--allow-infinite`, `--dscp`, `--ttl`, `--long-gap-multiplier`, `--max-long-gap-pct`, `--gap-log`, `--dry-run`, `--strict`, `--json`, `--no-tui` |
| `sprinkler sink` | Synchronous UDP receiver with bounded-memory histograms, loss/reorder tracking, compressed-release `rx_burst` detection, and optional multi-session stream resets | `--bind`, `--duration`, `--expect-interval`, `--expect-bytes`, `--expect-stamped`, `--long-gap-multiplier`, `--max-long-gap-pct`, `--max-loss-pct`, `--event-log`, `--multi-session`, `--json`, `--no-tui` |
| `sprinkler probe` | Connected-UDP pre-flight check confirming a discard target drops packets silently without ICMP `Port Unreachable` (`ECONNREFUSED`) or unexpected replies (no `sudo` needed) | `--config`, `--target`, `--dscp`, `--ttl`, `--count`, `--spacing`, `--wait`, `--json` |
| `sprinkler check` | Validates `sprinkler.toml` + CLI overrides and prints effective wire bitrate (`exit 0` valid, `exit 2` invalid) | `--config`, `--json`, plus all pacing/network overrides |
| `sprinkler selftest` | Runs TX pacer and UDP sink concurrently on `127.0.0.1:0`, asserting packet counts, zero loss/reorders, gap budgets, DSCP readback, and `< 200 ms` shutdown | `--duration`, `--interval`, `--payload-bytes`, `--spin-lead`, `--dscp`, `--json` |

### Post-run event correlation

Pair sender `--gap-log` and receiver `--event-log` JSONL files using the zero-dependency correlator in [`tools/correlate.py`](tools/correlate.py):

```bash
python3 tools/correlate.py --gap-log tx-gaps.jsonl --event-log rx-events.jsonl [--stalls stalls.csv]
```

Always retain the raw JSONL logs alongside correlation summaries for offline verification.

## Stamped Wire Format

In default `payload_mode = "stamped"` (`payload_bytes >= 20`, default `41 B` UDP = `69 B` IPv4+UDP wire):

| Offset | Field | Encoding |
| --- | --- | --- |
| `0..4` | Magic | ASCII `SPRK` (`0x53 0x50 0x52 0x4B`) |
| `4..12` | `seq` | Monotonic 0-based `u64` (big-endian) |
| `12..20` | `tx_ns` | Sender monotonic nanoseconds since run start (`u64`, big-endian) |
| `20..N` | Padding | Zero-filled to `payload_bytes` |

See [`SPEC.md`](SPEC.md) for the full technical specification and configuration schema.

## Formal Proofs (Lean 4)

Core pure logic (`wire`, `config`, `pacer`, `sink`) has a companion machine-checked Lean 4 proof suite under [`formal/`](formal/) verifying stamped header round-trip, DSCP bit-shift encoding, safety guardrails, `auto` `spin_lead` clamping, no-catch-up-burst slip handling, uncapped gap-log exactness, and sink sequence/late-recovery conservation (`0` `sorry`s):

```bash
cd formal && lake build
```

## Platform & Good-Citizenship Notes

- **Only target an IP/port you own or explicitly control.** A zero-server discard target is an unused UDP port dropped silently by your own firewall/NSG, verified once with `sprinkler probe`.
- **Avoid low-TTL dropping:** Never set small TTL values to discard packets inside an ISP's network (`ttl < 8` is rejected by validation).
- **Keep `dscp = "cs1"`:** Keeps bulk probe traffic below interactive queues on CAKE / FQ-CoDel routers.
- **macOS vs. Linux pacing:** On macOS, `QOS_CLASS_USER_INTERACTIVE` + `--spin-lead 500us` keeps headless pacing tight (~`7%` TX CPU at `600 pps`, ~`1–2%` at `400 pps`). On Linux, `sprinkler` achieves sub-50 µs pacing precision with minimal CPU (optional `chrt -f 50` or `CAP_SYS_NICE` eliminates scheduling jitter under heavy load).

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
