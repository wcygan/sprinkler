"""Optional unprivileged loopback OpenSSH integration test. No user config edits."""
import json
from pathlib import Path
import socket
import subprocess
import tempfile
import time

from test_service import BIN


def check(root):
    for name in ("host", "monitor", "control", "editor"):
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", root/name], check=True)
    with (root/"keys").open("w") as keys:
        for name in ("monitor", "control", "editor"):
            mode = "" if name == "monitor" else f" --{name}"
            cmd = f"{BIN} gateway --state {root}{mode}"
            print(f'restrict,command="{cmd}" ' + (root/f"{name}.pub").read_text().strip(), file=keys)
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    (root/"known").write_text(f"[127.0.0.1]:{port} " + (root/"host.pub").read_text())
    config = root/"sshd_config"
    config.write_text(f"""ListenAddress 127.0.0.1
Port {port}
HostKey {root}/host
PidFile {root}/pid
AuthorizedKeysFile {root}/keys
AuthenticationMethods publickey
PasswordAuthentication no
KbdInteractiveAuthentication no
UsePAM no
DisableForwarding yes
""")

    def ssh(role, *args):
        return subprocess.run(["ssh", "-T", "-F", "/dev/null", "-oIdentitiesOnly=yes",
                               "-oBatchMode=yes", "-oStrictHostKeyChecking=yes",
                               "-oUserKnownHostsFile=" + str(root/"known"),
                               "-i", root/role, "-p", str(port), "127.0.0.1", *args],
                              stdout=subprocess.PIPE, timeout=6)

    with subprocess.Popen(["/usr/sbin/sshd", "-D", "-e", "-f", config]) as daemon:
        try:
            with subprocess.Popen([BIN, "serve", "--state", root, "sprinkler.example.toml"]) as svc:
                try:
                    time.sleep(.5)
                    status = ssh("monitor", "status")
                    status.check_returncode()
                    v = json.loads(status.stdout)
                    assert v["access"] == "monitor" and v["observed"] == "stopped"
                    assert ssh("monitor", "pause", v["revision"]).returncode != 0
                    assert ssh("control", "start").returncode != 0
                    assert json.loads(ssh("control", "status").stdout)["access"] == "control"
                    assert json.loads(ssh("monitor", "status").stdout) == v
                    args = ("save", "evening", v["template"], "4000000", "41",
                            "stamped", "8", "500000", v["revision"])
                    assert ssh("control", *args).returncode != 0
                    assert ssh("editor", "start").returncode != 0
                    saved = json.loads(ssh("editor", *args).stdout)
                    assert saved["access"] == "editor" and saved["observed"] == "stopped"
                    assert saved["settings"]["evening"]["interval_ns"] == 4000000
                    assert ssh("editor", "remove", "standard-peak", saved["revision"]).returncode != 0
                finally:
                    svc.terminate()
        finally:
            daemon.terminate()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
