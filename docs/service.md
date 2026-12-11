# One sender per shared uplink

Designate one machine and one private state directory. Other computers only need the controller and an SSH client. Leave legacy startup tasks disabled. The service holds an OS file lock for the lifetime of the deployment. Another state directory, a legacy `run`, a sweep or another host is outside that lock. Never start a replacement during a partition. Confirm that the original owner has stopped first.

```text
Windows tray  ─┐
Mac menu bar ──┼── OpenSSH forced command ──┐
Benchmark ─────┘      monitor key           │
                                            ▼
Local scripts ── sprinkler ctl ────────► serve ── one TX thread ──► owned sink
                                      intent + owner lock
```

## Try it on loopback

Build with `cargo build --release` and put `target/release` on PATH. Use three terminals in the checkout. The example points at loopback. The first launch is stopped.

```sh
# Terminal 1
sprinkler sink --bind 127.0.0.1:54321 --multi-session --no-tui

# Terminal 2
sprinkler serve --state "$HOME/.sprinkler-demo" sprinkler.example.toml

# Terminal 3
state="$HOME/.sprinkler-demo"
sprinkler ctl --state "$state" status
sprinkler ctl --state "$state" start
sprinkler ctl --state "$state" pause
sprinkler ctl --state "$state" resume
sprinkler ctl --state "$state" stop
```

`serve` takes up to 32 TOMLs. Each filename stem is a public profile ID of up to 64 ASCII letters, numbers, dots, underscores or hyphens. Choose non-sensitive names. All files pass the normal validation before the listener opens. The first file supplies the initial choice. Select another with `ctl --state DIR profile NAME`. A running switch joins the old thread before launching the next. Paused and stopped switches stay idle. Each TX session opens fresh logs at the configured paths, so archive logs before a switch or resume if you need them. Use dedicated log paths outside the state directory.

The directory contains an ephemeral loopback port and random control capability. Keep it private to the service account (0700 on Unix, an owner-only ACL on Windows). Keep the parent directory trusted. Never share the endpoint file. The service writes intent by syncing a temporary file and renaming it. A deliberate pause or stop survives a crash. An explicitly infinite active profile starts again under supervision. A finite run disarms restart before sending. Pausing consumes elapsed time and a profile switch can only shorten the remaining finite budget. Use a fresh local start after completion. Stop leaves the supervisor available for inspection. Terminating the supervisor alone preserves its saved intent.

## Profile ownership

The first TOML supplies the destination, bind address, duration, TTL, logging and safety policy for new profiles and the [three standard profiles](measurement.md#standard-profiles). Reserve `standard-peak`, `standard-balanced` and `standard-light` for the service. An exact operator match keeps its public ID and becomes locked. Presets outside the host limits are unavailable. The sender rejects changes, removal and exact copies of locked settings. The 32-profile limit counts operator files and saved custom profiles, excluding synthesized presets.

The editor stores overrides in the private `intent` file. It never rewrites TOMLs. A restart revalidates saved profiles against the current operator files. Keep the first file and template names stable. Back up the intent and TOMLs together before changing the deployment. A missing template or invalid override prevents startup. Restore the matching files to recover.

Saving an inactive profile changes the revision without restarting transmission. Applying changes to the active profile or restoring its defaults restarts a running session, including its log files. The finite budget still applies. Paused and stopped states stay idle.

## Status contract v1

Every successful call prints a JSON object. `requested` is running, paused or stopped. `observed` can also be starting, stale, degraded or failed. `revision` changes on a service restart or transition, including an intervening pause and resume. `session` is the active worker's opaque identity, null when idle. It is separate from the wire session timestamp. `profile`, `profiles` and `effective` describe the selected name, allowed choices and validated settings without socket addresses or file paths.

`pps` is sampled roughly every 250 ms. `sample_age_ms` is the age at the source, with fresh idle observations at zero. `progress_age_ms` measures time since the last sample that advanced. No progress beyond the greater of two seconds and three intervals is stale. Check `packets_sent`, `write_errors`, `long_gaps`, `long_gap_pct`, `max_gap_us`, `slipped_slots` and `effective_spin_us`. A session with a write error or a gap fraction above its configured budget is degraded. A successful UDP write cannot confirm delivery. Check the sink independently. Lost contact means unknown. Reconnect and read status before acting. A binding or logging failure can leave a failed worker. Correct the local fault, stop and start locally, then confirm increasing counts.

## Pair a device

For the standard per-user installation, use the [interactive setup in the README](../README.md#install-the-controller-from-source). The instructions below cover manual pairing, nonstandard paths and scripts.

Opt in by installing a separate Ed25519 public key per device and role in the sender account's OpenSSH `authorized_keys`. Generate on the client with `ssh-keygen -t ed25519 -f ~/.ssh/sprinkler-monitor` and keep the private half there. Use a passphrase and SSH agent. Verify the host key through an already trusted channel. Substitute the actual absolute paths and public keys. Each entry is one line.

```text
restrict,command="/Users/USER/.local/bin/sprinkler gateway --state /Users/USER/.local/state/sprinkler" ssh-ed25519 MONITOR_PUBLIC_KEY
restrict,command="/Users/USER/.local/bin/sprinkler gateway --state /Users/USER/.local/state/sprinkler --control" ssh-ed25519 CONTROL_PUBLIC_KEY
```

Use dedicated aliases in the client's OpenSSH config. Avoid sharing multiplexed sessions across roles. Ensure the key has no unrestricted entry.

```text
Host sprinkler-monitor
    IdentityFile ~/.ssh/sprinkler-monitor
Host sprinkler-control
    IdentityFile ~/.ssh/sprinkler-control
Host sprinkler-monitor sprinkler-control
    HostName sender.example.invalid
    User USER
    IdentitiesOnly yes
    ControlPath none
    StrictHostKeyChecking yes
    BatchMode yes
```

Monitor keys may only request `status`. Control keys may also submit `pause REV`, `resume REV` or `profile NAME REV`. An editor key adds `--editor` instead of `--control`. It grants all control commands plus these revision-checked operations:

```text
save NAME TEMPLATE INTERVAL_NS BYTES stamped|zero DSCP AUTO_OR_NS REV
reset NAME REV
remove NAME REV
```

Use `settings[NAME].base` for an existing profile or `template` for a new one. DSCP is an integer from 0 to 63. The spin field accepts `auto`, `adaptive` or nanoseconds. `reset` clears an override on a nonstandard operator file. `remove` only applies to inactive custom profiles. The same commands work with local `ctl`. The `settings` map includes the standard name for locked entries and `can_create` reports capacity at the top level.

The forced command parses a fixed grammar without evaluating the original command. It never accepts an address, arbitrary config, start or stop. Revoke by removing the corresponding key line and terminating any surviving sessions for that key. Test that the alias can no longer read status.

```sh
ssh sprinkler-monitor status
rev=$(ssh sprinkler-control status | python3 -c 'import json,sys; print(json.load(sys.stdin)["revision"])')
ssh sprinkler-control pause "$rev"
```

Use the revision from each response. A stale write returns nonzero with `error=conflict` and current status. After a lost reply read status, accept an already satisfied request or review the new revision before retrying. Acknowledgement may show starting. Wait for running and increasing counts.

## Desktop controller

Follow the [controller installation guide](../README.md#install-the-controller-from-source) for a per-user tray installation. Keep connection details in your local OpenSSH config.

Use Rust 1.100 or newer for the isolated GPUI workspace. On Windows use the MSVC toolchain and Windows SDK. Linux needs GTK 3, AppIndicator and the GPUI graphics dependencies listed in [CI](../.github/workflows/ci.yml). The sender build has no GUI dependency.

```sh
cd desktop
cargo build --release --locked
target/release/sprinkler-desktop sprinkler-control
# A local service uses sprinkler from PATH
target/release/sprinkler-desktop "local:$HOME/.sprinkler-demo"
```

A shortcut can pass the SSH alias and optional second argument `--hidden`. Use Show Sprinkler to reopen. The Refresh control selects a two or ten second polling interval. Close the panel to stop polling. Quit controller exits without sending a command. Monitor connections omit controls. If the desktop lacks a visible tray, build with `--no-default-features` for a standalone window. The Linux prototype runs GTK on a dedicated thread. Windows uses a notification icon and macOS a menu bar item. Native behavior was exercised on Apple Silicon only. With a debug tray build, `python3 idle.py` measured 0.0078% of a core over ten hidden seconds, zero package idle wakeups and two interrupt wakeups on one Mac. Repeat on the intended host.

## Supervised handoff and rollback on macOS

Use your own LaunchAgent filename in place of `org.example.sprinkler.plist`.

1. Back up the installed executable, TOML and LaunchAgent. Validate the candidate with `check --config` and run its loopback selftest. Record the existing job label and settings. Keep Windows startup disabled.
2. During an approved change window, boot out the old LaunchAgent with `launchctl bootout gui/$(id -u) "$HOME/Library/LaunchAgents/org.example.sprinkler.plist"`. Verify the old process has exited. Stop any other sender before proceeding.
3. Install the candidate at `~/.local/bin/sprinkler`. Keep the existing label, log paths, RunAtLoad, KeepAlive, **ProcessType = Interactive** and **LegacyTimers = true**. Set ProgramArguments to the five separate strings below with actual absolute paths. launchd does not expand a tilde.
   ```text
   /Users/USER/.local/bin/sprinkler
   serve
   --state
   /Users/USER/.local/state/sprinkler
   /Users/USER/.config/sprinkler/default.toml
   ```
4. Run `plutil -lint` on the plist and bootstrap it with `launchctl bootstrap gui/$(id -u) "$HOME/Library/LaunchAgents/org.example.sprinkler.plist"`. Check local status against the previous interval, payload, DSCP, duration and spin policy. Move any old command-line overrides into the TOML before starting. Start locally if stopped and intended to run. Confirm progress from a second device and compare sink health. Preserve an intentional pause.
5. For rollback, stop locally, boot out the job, confirm TX has exited, restore all three backups and bootstrap the old job only if it should send. A legacy executable will ignore the service's paused state. For a host handoff confirm stop and disable the previous job before enabling the next one. Never delete a live lock file.

Run `cargo build`, `python3 -m unittest discover -s tools` and optionally `python3 tools/ssh_smoke.py` from the repository root. The latter uses disposable keys and an unprivileged loopback sshd. The service fixture uses SIGSTOP/SIGCONT to simulate a long scheduler stall, closes the UDP receiver, kills and restarts the service and verifies the finite budget and durable pause. Test actual sleep and Ethernet loss separately on a staging host with a controlled sink.
