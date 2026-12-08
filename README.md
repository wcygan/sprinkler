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

- `sprinkler run`: Runs the one-way UDP pacer using `sprinkler.toml` (plus CLI overrides `--target`, `--interval`, `--payload-bytes`, `--duration`, `--dscp`, `--gap-log`, `--dry-run`, `--strict`, `--json`, `--no-tui`). Opens a live `ratatui` dashboard with a gap-jitter sparkline on interactive TTYs.
- `sprinkler check`: Validates `sprinkler.toml` and prints the resolved effective configuration and exact IP+UDP wire bitrate. Exits `0` on valid config, `2` on validation error.
- `sprinkler sink`: Synchronous UDP receiver for local or LAN verification (`--bind`, `--duration`, `--expect-interval`, `--expect-bytes`, `--max-long-gap-pct`, `--max-loss-pct`, `--json`, `--no-tui`).
- `sprinkler selftest`: Runs the TX pacer and UDP sink concurrently on `127.0.0.1:0`, asserting packet count, zero loss/reorders/size mismatches, sender & receiver gap budgets, DSCP socket readback, and clean shutdown within 200 ms.

## Deployment & Good-Citizenship Notes

- **Only target an IP/port you own or explicitly control.** A zero-server setup is an unused UDP port blocked by a cloud firewall/NSG (for example, Azure NSG default `DenyAllInBound` or `nftables drop`), verified once with `tcpdump icmp` to confirm zero ICMP `Port Unreachable` replies.
- **Avoid low-TTL dropping:** Never set small TTL values to drop packets inside an ISP's network (`ttl < 8` is rejected by configuration validation).
- **Keep `dscp = "cs1"`** so local router queues (CAKE / FQ-CoDel) always place interactive traffic ahead of `sprinkler`.
- **Linux hosts pace best:** On Linux, `sprinkler` achieves sub-50 µs pacing precision with minimal CPU; optional `chrt -f 50` (or `CAP_SYS_NICE`) further eliminates scheduling jitter under heavy system load.

## License

Dual-licensed under MIT or Apache-2.0.
