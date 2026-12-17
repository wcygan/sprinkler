# `sprinkler`

A lightweight, constant-cadence, **one-way UDP packet pacer** written in pure synchronous Rust (`std::thread` + `socket2` + `ratatui`), split into a `#![no_std]`, zero-dependency functional core (`crates/sprinkler-core`) formally verified in [Lean 4](formal/) directly from extracted Rust MIR via [Charon + Aeneas](https://github.com/AeneasVerif/aeneas), and a thin imperative CLI shell (`crates/sprinkler-cli`).

Built for precision network latency diagnostics, DOCSIS/MAC grant-continuity testing, and reproducible one-way UDP pacing without async runtime jitter, hot-loop heap allocations, or return-path echo traffic.

**One shared sender** — [Run the supervised service](docs/service.md). [Install the controller from source](#install-the-controller-from-source). [Verify benchmark windows and compare spin policies or packet rates](docs/measurement.md).

**Packet spacing experiment** — [Check or rehearse a finite even/grouped crossover](docs/spacing.md). The normal service keeps its constant pacing.

**Live terminal dashboard** — real-time throughput, inter-packet gap sparkline, and health telemetry while `sprinkler run` paces traffic:

![sprinkler live terminal dashboard](docs/tui-preview.png)

**How it fits on your network** — `sprinkler` runs strictly on client-owned endpoints, sending a tiny one-way `DSCP CS1` trickle across your ISP to keep shared uplinks warm with zero return traffic:

![sprinkler network topology](docs/topology.webp)

## Install the controller from source

Use one supervised sender per uplink. Other machines run only the controller. The controller can reach the same sender over **direct LAN** or **Tailscale**. It never starts a second packet stream.

### 1. Prepare the sender once

For profile editing, build both the sender and controller from this revision. The sender’s status should include `settings`. If an older sender is running, schedule a [supervised upgrade](docs/service.md#supervised-handoff-and-rollback-on-macos). Otherwise follow the [sender setup guide](docs/service.md). The automatic pairing flow expects a macOS or Linux sender with OpenSSH, the executable at `~/.local/bin/sprinkler` and the service state at `~/.local/state/sprinkler`. On the sender, confirm the service can answer:

```sh
~/.local/bin/sprinkler ctl --state ~/.local/state/sprinkler status
```

### 2. Build on each client

Use a source checkout on the device where the tray icon should appear. Install Git, Python 3.9+, OpenSSH Client and Rust 1.100+ with Cargo. If using rustup, check `rustc --version` and run `rustup update stable` if needed.

| Client | Additional build requirements | Run from the checkout |
| --- | --- | --- |
| Windows | MSVC Rust toolchain, Visual Studio Build Tools with **Desktop development with C++** and the Windows SDK including `fxc.exe` | `py desktop/install.py --login` |
| macOS | Xcode Command Line Tools (`xcode-select --install`) | `python3 desktop/install.py --login` |
| Linux | GTK 3, AppIndicator and [graphics libraries](desktop/README.md#linux) | `python3 desktop/install.py --login` |

For a fresh checkout, run:

```sh
git clone https://github.com/wcygan/sprinkler.git
cd sprinkler
```

Run the command in the table **as your normal user**. Setup builds the Rust controller locally from the locked dependencies, installs it for your account and opens the status panel. `--login` also starts it hidden at sign-in. Omit that flag for manual launch.

To create and change custom profiles, add **`--editor`** to the install command. For example, run `py desktop/install.py --login --editor` on Windows or `python3 desktop/install.py --login --editor` on macOS. The default control role can select profiles, pause and resume. Existing pairings keep their role until you explicitly pair again.

### 3. Choose the sender when prompted

Enter the SSH address of the machine that runs Sprinkler. This is independent of the UDP destination. Substitute your actual sender account and address locally.

| Route | Example input | Requirement |
| --- | --- | --- |
| Direct LAN | `operator@192.0.2.10` | Use the sender’s actual LAN address or local DNS name. |
| Tailscale | `operator@sender.example.ts.net` | Both devices must be connected to the tailnet. Use the sender’s MagicDNS name or Tailscale IP. |
| Existing SSH alias | `my-sender` | The alias must resolve to a direct SSH connection. |

Confirm the requested role and authenticate to the sender once. On a first connection, compare the host fingerprint with the sender’s trusted host key before accepting it. Setup generates a device key, authorizes only the Sprinkler gateway and verifies a live status response before saving the connection. Use `--monitor` for read-only access. For Tailscale, use the sender’s ordinary OpenSSH server over the tailnet so the restricted key is enforced.

### 4. Check and control

Choose **Show Sprinkler** from the menu bar or tray. **Overview** shows the live rate, gaps, errors and sample age. **Pause** persists across restarts. **Resume** starts a fresh session. A stopped sender requires a local start. Closing the window stops polling. Quitting the controller leaves the sender running.

### 5. Choose or create a profile

Select a name in the sidebar to inspect it. The checkmark marks the sender’s current profile. **Use profile** switches to the one you’re viewing. Switching restarts a running session and leaves a paused sender paused.

| Standard profile | Nominal rate | When to use it |
| --- | ---: | --- |
| Peak gaming | 600 pps | First choice for gaming during heavy congestion |
| Balanced | 400 pps | Lower upload cost with tight pacing |
| Light | 200 pps | Lowest traffic of the three, tested separately |

Standard profiles are locked. They can’t be edited, removed or duplicated. [See the measurements and limitations](docs/measurement.md#standard-profiles). A sender only offers presets that fit its local safety limits.

With **Editor access**, choose **New profile** and enter a name and rate. Adjust the payload size and format, DSCP and spin policy. Check the estimated bandwidth. **Create profile** saves it on the sender without switching. Select **Use profile** when ready. **Apply changes** to a running custom profile restarts its session. The sender retains control of the UDP destination, duration, safety limits and logs.

To check the saved connection or choose another route without rebuilding, run the following commands separately. Use `py` in place of `python3` on Windows.

```sh
python3 desktop/install.py --check
python3 desktop/install.py --pair-only --editor
```

Quit the controller before changing targets and reopen it afterward. See [device setup and troubleshooting](desktop/README.md) for key storage, revocation, upgrades and manual pairing.

## Highlights

- **Pure synchronous pacing, zero hot-loop allocations:** Runs on a dedicated OS thread with sleep + bounded spin-wait (`spin_lead = "auto"` is clamped to `≤ interval / 2`, so it never silently pure-spins a core) and stack-allocated `GapHistogram` percentiles (`p50` / `p99` / `p99.9`).
- **Strictly one-way UDP + `DSCP CS1` bulk marking:** Never echoes traffic back toward the sender, verifies `IP_TOS` / `IPV6_TCLASS` socket readback, and defaults to `DSCP CS1` (`0x20`) so router queues (CAKE / FQ-CoDel) always prioritize interactive traffic ahead of `sprinkler`.
- **Live `ratatui` TUI + uncapped UTC JSONL logs:** Renders a real-time dashboard on interactive TTYs (throughput, long-gap budget, health, and gap-jitter sparkline), or emits machine-readable `--json` summaries and uncapped UTC RFC 3339 `--gap-log` / `--event-log` streams (`wake_overshoot_us`, `send_us`, `missing_seq`, `late_recovery`, `rx_long_gap`, `rx_burst`, `session_reset`).
- **Unprivileged macOS QoS elevation & per-thread CPU telemetry:** Automatically requests `QOS_CLASS_USER_INTERACTIVE` (`crates/sprinkler-cli/src/qos.rs`) on macOS so headless SSH or `launchd` sessions avoid background timer coalescing, and reports exact per-thread `tx_cpu_pct` / `rx_cpu_pct` via `CLOCK_THREAD_CPUTIME_ID`.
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
| `sprinkler serve` | Supervise a single sender with persistent controls | `--state DIR PROFILE.toml ...` |
| `sprinkler ctl` | Read status or control the local service | `--state DIR status`, `start`, `pause`, `resume`, `stop`, `profile NAME` |
| `sprinkler gateway` | Restrict SSH clients to status, control or profile editing | `--state DIR`, `--control`, `--editor` |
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

## Formal Verification (Charon + Aeneas → Lean 4)

The workspace separates pure logic from OS I/O:

- **`crates/sprinkler-core`** (`#![no_std]`, zero dependencies): `wire`, `guardrails`, `pacer`, `histogram`, `sink` (with a fixed-capacity `[u64; 1024]` `MissingWindow` replacing `HashSet`), and `time` (Howard Hinnant's UTC calendar).
- **`crates/sprinkler-cli`**: thin imperative shell handling CLI parsing, sockets, OS threads, QoS, JSONL logging, and the `ratatui` TUI.

`./scripts/extract-aeneas.sh` extracts `crates/sprinkler-core` via Charon + Aeneas into `formal/SprinklerCore/{Types,Funs}.lean` with **zero external axioms**. Six Lean 4 proof modules under [`formal/SprinklerProofs/`](formal/SprinklerProofs/) prove invariants directly against the extracted Rust MIR with **zero `sorry`s** and **zero custom axioms**:

| Module | Verified properties on extracted Rust MIR |
| --- | --- |
| `Guardrails.lean` | `validate_guardrails` panic-freedom + simultaneous soundness of all safety invariants; `dscp_to_tos`; `wire_packet_bytes`; `clamp_auto_spin_lead` |
| `Wire.lean` | `write_u64_be` / `read_u64_be` byte-level framing; short-buffer rejection; full `decode_stamped(encode_stamped(buf, seq, tx_ns))` round-trip |
| `Pacer.lean` | `PacerScheduleCore::advance` panic-freedom, normal cadence, and no-catch-up-burst slip policy; `compute_wake_overshoot_ns`; `is_long_gap` |
| `Histogram.lean` | `bucket_index` `< 770` bounds, `record_ns` panic-freedom & count increment, `percentile_upper_us` bounds |
| `Sink.lean` | `MissingWindow` `≤ 1024` capacity invariant, `on_invalid_magic` accounting, in-order progression, `--multi-session` reset, `BurstTrackerCore::flush` |
| `Time.lean` | `civil_from_days` and `unix_ns_to_utc_parts` panic-freedom and valid calendar/wall-clock ranges for all `u64` timestamps |

## Portable Dev Environment (`nix develop`)

A [`flake.nix`](flake.nix) provides a reproducible cross-platform shell (`rustc`, `cargo`, `clippy`, `rustfmt`, `elan`/`lake`, and `sprinkler-fetch-aeneas`):

```bash
# Enter the portable dev shell
nix develop

# Run Rust tests and Lean 4 proofs
cargo test --workspace -- --test-threads=1
(cd formal && lake build)

# Re-extract crates/sprinkler-core -> formal/SprinklerCore/ (prebuilt Charon + Aeneas)
sprinkler-fetch-aeneas
./scripts/extract-aeneas.sh

# Or build Charon + Aeneas from source via the pinned upstream flake
nix develop .#aeneas --command ./scripts/extract-aeneas.sh
```

You can also build the release binary directly with `nix build`.

## Platform & Good-Citizenship Notes

- **Only target an IP/port you own or explicitly control.** A zero-server discard target is an unused UDP port dropped silently by your own firewall/NSG, verified once with `sprinkler probe`.
- **Avoid low-TTL dropping:** Never set small TTL values to discard packets inside an ISP's network (`ttl < 8` is rejected by validation).
- **Keep `dscp = "cs1"`:** Keeps bulk probe traffic below interactive queues on CAKE / FQ-CoDel routers.
- **macOS vs. Linux pacing:** On macOS, `QOS_CLASS_USER_INTERACTIVE` + `--spin-lead 500us` keeps headless pacing tight (~`7%` TX CPU at `600 pps`, ~`1–2%` at `400 pps`). On Linux, `sprinkler` achieves sub-50 µs pacing precision with minimal CPU (optional `chrt -f 50` or `CAP_SYS_NICE` eliminates scheduling jitter under heavy load).

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
