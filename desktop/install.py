"""Build Sprinkler Controller locally and pair it with one supervised sender."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import plistlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
HOME = Path.home()
SSH = HOME / ".ssh"
CONFIG = SSH / "sprinkler-controller.conf"
ALIAS = "sprinkler-controller"
WINDOWS = sys.platform == "win32"
MAC = sys.platform == "darwin"


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def build():
    target = ROOT / "target"
    cargo = ["cargo"]
    # Some package-manager installations take precedence over rustup on PATH.
    version = run("rustc", "--version", capture_output=True, text=True, cwd=ROOT).stdout
    if tuple(map(int, version.split()[1].split(".")[:2])) < (1, 100):
        if not shutil.which("rustup") or "1.100.0-" not in run(
                "rustup", "toolchain", "list", capture_output=True, text=True).stdout:
            raise ValueError("Use Rust 1.100+ or run rustup toolchain install 1.100.0.")
        cargo = ["rustup", "run", "1.100.0", "cargo"]
    run(*cargo, "build", "--release", "--locked", "--target-dir", target, cwd=ROOT)
    return target / "release" / ("sprinkler-desktop.exe" if WINDOWS else "sprinkler-desktop")


def check(config, role=None):
    if not config.is_file():
        raise ValueError("No connection configured. Run setup with --pair-only.")
    reply = run("ssh", "-F", config, "-T", "-oBatchMode=yes", "-oStrictHostKeyChecking=yes",
                "-oConnectTimeout=5", "--", ALIAS, "status", capture_output=True, timeout=12)
    data = json.loads(reply.stdout)
    if not isinstance(data, dict):
        raise ValueError("Unexpected status response.")
    if (data.get("version") != 1 or data.get("access") not in ("control", "monitor", "editor")
            or not data.get("revision") or (role and data["access"] != role)):
        raise ValueError("Expected a v1 restricted gateway with the selected role.")
    if data["access"] == "editor" and not data.get("settings"):
        raise ValueError("Upgrade the supervised sender to enable profile editing.")
    print(f"Connected ({data['access']}) - {data['observed']}, profile {data['profile']}, "
          f"{data['pps']:.1f} packets/s")


def resolve(target):
    if not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.@:-]*", target):
        raise ValueError("Enter an SSH alias or user@hostname.")
    lines = run("ssh", "-G", "-T", "--", target, text=True, capture_output=True).stdout.splitlines()
    options = {}
    for line in lines:
        name, _, value = line.partition(" ")
        if name in ("hostname", "user", "port", "hostkeyalias"):
            if not re.fullmatch(r"[A-Za-z0-9_.:-]+", value):
                raise ValueError("Use a simple SSH hostname and account.")
            options[name] = value
        if name in ("proxyjump", "proxycommand") and value != "none":
            raise ValueError("Automatic pairing requires a direct SSH connection.")
    if not {"user", "hostname", "port"}.issubset(options):
        raise ValueError("OpenSSH did not resolve the user, hostname and port.")
    return options


def authorize(public, role):
    # Only a validated public key is sent. The sender resolves its own paths.
    if not re.fullmatch(r"ssh-ed25519 [A-Za-z0-9+/=]+ sprinkler-controller", public):
        raise ValueError("Unexpected public key format.")
    option = {"monitor": "", "control": " --control", "editor": " --editor"}[role]
    return f'''set -eu
umask 077
bin="$HOME/.local/bin/sprinkler"
state="$HOME/.local/state/sprinkler"
"$bin" ctl --state "$state" status >/dev/null
mkdir -p "$HOME/.ssh"
keys="$HOME/.ssh/authorized_keys"
touch "$keys"
case "$HOME" in *[!A-Za-z0-9_./-]*) echo "Unsupported home directory" >&2; exit 1;; esac
entry="restrict,command=\\"$bin gateway --state $state{option}\\" {public}"
if ! grep -qxF "$entry" "$keys"; then
    if grep -qF '{public.split()[1]}' "$keys"; then
        echo "Key already registered with different permissions" >&2
        exit 1
    fi
    printf '\\n%s\\n' "$entry" >> "$keys"
fi
'''


def pair(target, role):
    options = resolve(target)
    SSH.mkdir(mode=0o700, exist_ok=True)
    identity = json.dumps([options, role], sort_keys=True).encode()
    key = SSH / ("sprinkler-" + hashlib.sha256(identity).hexdigest()[:16])
    profile = [f"Host {ALIAS}", *(f"    {k} {v}" for k, v in options.items()),
               f"    IdentityFile ~/.ssh/{key.name}", "    IdentitiesOnly yes",
               "    IdentityAgent none", "    StrictHostKeyChecking yes", "    BatchMode yes"]
    print(f"Pairing as {role}. This adds a restricted key to the sender's authorized_keys.")
    if input("Continue? [y/N] ").lower().strip() not in ("y", "yes"):
        raise ValueError("Pairing cancelled.")
    if not key.exists():
        run("ssh-keygen", "-q", "-t", "ed25519", "-C", ALIAS, "-N", "", "-f", key)
    public = key.with_suffix(".pub").read_text().strip()
    run("ssh", "-T", "-oStrictHostKeyChecking=ask", "-oClearAllForwardings=yes",
        "-oForwardAgent=no", "--", target, "sh", "-s",
        input=authorize(public, role).encode())
    # Keep a known-good target on failure. Do not edit the user's SSH config.
    with tempfile.TemporaryDirectory(dir=SSH) as tmp:
        candidate = Path(tmp) / "config"
        candidate.write_bytes(("\n".join(profile) + "\n").encode())
        check(candidate, role)
        candidate.replace(CONFIG)
    print(f"Paired. Your public key is {key.name}.pub in your local .ssh directory.")


def copy_binary(source, binary):
    binary.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=binary.parent) as tmp:
        staged = Path(tmp) / binary.name
        shutil.copy2(source, staged)
        staged.replace(binary)


def install(source, login, hidden):
    if MAC:
        app = HOME / "Applications/Sprinkler.app"
        contents = app / "Contents"
        binary = contents / "MacOS/sprinkler-desktop"
        binary.parent.mkdir(parents=True, exist_ok=True)
        info = dict(CFBundleExecutable=binary.name, CFBundleIdentifier="org.sprinkler.controller",
                    CFBundleName="Sprinkler", CFBundlePackageType="APPL", CFBundleVersion="1",
                    LSUIElement=True, NSHighResolutionCapable=True)
        (contents / "Info.plist").write_bytes(plistlib.dumps(info))
        copy_binary(source, binary)
        run("codesign", "--force", "--sign", "-", app)
        if login:
            label = info["CFBundleIdentifier"]
            agent = HOME / "Library/LaunchAgents" / (label + ".plist")
            agent.parent.mkdir(parents=True, exist_ok=True)
            agent.write_bytes(plistlib.dumps(dict(Label=label, RunAtLoad=True,
                              ProgramArguments=[str(binary), "--hidden"])))
        run("open", app, *(["--args", "--hidden"] if hidden else []))
    elif WINDOWS:
        run("powershell.exe", "-NoProfile", "-File", ROOT / "shortcuts.ps1",
            source, *(["-StartAtLogin"] if login else []), *(["-Hidden"] if hidden else []))
    else:
        binary = HOME / ".local/bin/sprinkler-desktop"
        copy_binary(source, binary)
        entry = ('[Desktop Entry]\nType=Application\nName=Sprinkler\n'
                 f'Exec="{binary}"')
        for path, args in [(".local/share/applications", ""), (".config/autostart", " --hidden")]:
            if args and not login:
                continue
            shortcut = HOME / path / "sprinkler-controller.desktop"
            shortcut.parent.mkdir(parents=True, exist_ok=True)
            shortcut.write_text(entry + args + "\n")
        subprocess.Popen([binary] + (["--hidden"] if hidden else []), start_new_session=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sender", help="sender SSH alias or user@host (default: prompt or reuse)")
    access = parser.add_mutually_exclusive_group()
    access.add_argument("--editor", action="store_true", help="allow bounded profile editing")
    access.add_argument("--monitor", action="store_true", help="pair a read-only key")
    parser.add_argument("--login", action="store_true", help="start hidden at sign-in")
    parser.add_argument("--hidden", action="store_true", help="launch straight into the tray")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify saved connection only")
    mode.add_argument("--pair-only", action="store_true", help="change target without reinstalling")
    mode.add_argument("--offline", action="store_true", help="install without contacting a sender")
    args = parser.parse_args()
    if args.offline and (args.sender or args.monitor or args.editor):
        parser.error("--offline cannot pair a sender")
    if args.check:
        check(CONFIG)
        return
    if not args.offline:
        if args.sender or args.pair_only or args.monitor or args.editor or not CONFIG.is_file():
            target = args.sender or input("Sender SSH alias or user@host: ").strip()
            pair(target, "monitor" if args.monitor else "editor" if args.editor else "control")
        else:
            check(CONFIG)
    if not args.pair_only:
        install(build(), args.login, args.hidden)
        print("Installed Sprinkler Controller. Choose Show Sprinkler from the tray or menu bar.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError, EOFError) as error:
        sys.exit(f"Setup failed: {error}")
