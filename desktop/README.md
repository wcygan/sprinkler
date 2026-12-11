# Sprinkler Controller

Start with the [source installation walkthrough](../README.md#install-the-controller-from-source). The GPUI workspace is separate from the headless CLI. All clients build their own executable using `cargo build --release --locked` in this directory.

## Pairing and access

Run these examples from the repository root. On Windows use `py` instead of `python3`.

| Task | Command |
| --- | --- |
| Build, pair and open the panel | `python3 desktop/install.py` |
| Use an existing direct SSH alias and start at login | `python3 desktop/install.py --sender my-sender --login` |
| Pair with custom profile editing | `python3 desktop/install.py --editor --pair-only` |
| Pair as a monitor | `python3 desktop/install.py --monitor --pair-only` |
| Change sender or switch between LAN and Tailscale | `python3 desktop/install.py --pair-only` |
| Verify the current route without changing it | `python3 desktop/install.py --check` |
| Build and install before pairing | `python3 desktop/install.py --offline` |

Setup needs a normal SSH login to the sender account for initial enrollment. It asks before writing a restricted public key to that account's `~/.ssh/authorized_keys`. The client stores a dedicated Ed25519 key under `~/.ssh/sprinkler-<id>` and connection settings in `~/.ssh/sprinkler-controller.conf`. These files stay outside the repository. The key has no passphrase so the tray can reconnect unattended. Protect it like a password. A monitor can only read status. Control adds pause, resume and approved profile selection. An editor can also save custom profiles within the sender’s limits. It cannot start or stop a deployment or open a shell.

Each client has one selected route. The app uses the saved host, user, port and optional host key alias. It never automatically switches networks or falls back to a different sender. Tailscale can use a direct physical LAN path while still addressing the sender over its tailnet. Keep Tailscale connected for that route. A failed verification leaves the previous client configuration intact. An authorized key may already have been added on the new sender.

To **revoke** access, find the IdentityFile in the saved config and match its `.pub` contents to the sender's authorized key line. Remove that specific line from the sender and terminate any remaining connections using it. Test with `--check`. Switching targets or selecting monitor mode leaves any previously authorized keys in place. Revoke old keys explicitly, including keys for earlier routes.

For custom sender paths, jump hosts or a passphrase-protected key, use the [manual setup](../docs/service.md#pair-a-device). You can pass the restricted alias directly to the compiled executable, for example `desktop/target/release/sprinkler-desktop sprinkler-control`. The local form `sprinkler-desktop local:/absolute/state/dir` uses the CLI on PATH.

## Reading the panel

The blue line shows the last minute of send rates sampled while the panel is open. The dashed line marks the target. Changing the refresh interval only affects polling. Closing the panel stops polling and leaves the sender running.

The highlighted sidebar item is the page you’re viewing. A checkmark indicates the sender’s selection. Click a locked standard profile to see its measurements and settings. **Use profile** restarts a running session with fresh counters. Paused and stopped senders stay idle. Monitor access hides actions that change the sender.

With editor access, **New profile** starts a separate draft with an empty rate. Use a name of 1–64 ASCII letters, numbers, dots, underscores or hyphens. **Create profile** saves it without switching. For an existing custom profile, **Revert** drops local edits. **Restore defaults** clears saved overrides on an operator-supplied profile. Select a different profile before removing a custom one. Only the sender can change destinations and safety limits.

The preview includes IP and UDP headers. Stamped packets need at least 20 bytes. A fixed spin lead cannot exceed one interval. Auto uses the platform default capped at half an interval. Adaptive is experimental. Keep [the pacing tradeoffs](../docs/measurement.md#spin-comparison) in mind before changing it.

If the connection drops, leave the editor open to retain your draft. If another client changes the sender, review the new state before reapplying. The editor won’t silently overwrite a newer revision.

Use Tab and Shift+Tab to move between controls. Command-comma on macOS or Ctrl-comma on Windows and Linux opens the selected profile. Command-N or Ctrl-N starts a new custom profile. Escape returns to Overview or closes the window.

## Linux

On Ubuntu, install the native packages used by the desktop CI check.

```sh
sudo apt-get update
sudo apt-get install build-essential pkg-config libgtk-3-dev libayatana-appindicator3-dev libxkbcommon-x11-dev libwayland-dev libfontconfig1-dev libxcb1-dev libx11-xcb-dev libasound2-dev
```

When the desktop has no tray, build and run the window directly with `cargo run --manifest-path desktop/Cargo.toml --locked --release --no-default-features` after pairing.

## Troubleshooting and upgrades

- **SSH failed** — verify `ssh user@host` works from that client. For a new host, check its fingerprint using a trusted channel. On a Unix sender, `ssh-keygen -lf /etc/ssh/ssh_host_ed25519_key.pub` prints its Ed25519 fingerprint. The gateway requires OpenSSH forced commands. An SSH service that ignores authorized_keys restrictions cannot provide this contract.
- **Disconnected** — the sender's state is unknown. Run `python3 desktop/install.py --check`. If a LAN address changed, pair again. Never start another sender because the controller lost contact.
- **Upgrade** — quit via the tray, update the checkout and rerun the source installer. Existing pairing is reused. The optional `--hidden` flag starts the current session in the tray.
- **Uninstall** — quit and remove the per-user files below. Only installations using `--login` create the login entry. Revoke access separately.

| OS | Installation | Login entry |
| --- | --- | --- |
| macOS | `~/Applications/Sprinkler.app` | `~/Library/LaunchAgents/org.sprinkler.controller.plist` |
| Windows | `%LOCALAPPDATA%\SprinklerController` and the Sprinkler Controller shortcut in `shell:programs` | Sprinkler Controller shortcut in `shell:startup` |
| Linux | `~/.local/bin/sprinkler-desktop` and `~/.local/share/applications/sprinkler-controller.desktop` | `~/.config/autostart/sprinkler-controller.desktop` |
