{
  description = "sprinkler — pure-synchronous UDP pacer with Aeneas-verified Lean 4 core";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    # Pinned to the exact Aeneas + Charon commit used to generate formal/SprinklerCore/.
    # Only evaluated when entering `nix develop .#aeneas`.
    aeneas.url = "github:AeneasVerif/aeneas/0a8562fa5bf989a4ecfd7d89af51f6b70509142b";
  };

  outputs = { self, nixpkgs, flake-utils, aeneas }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };

        aeneasReleaseTag = "nightly-2026.12.08-0a8562f";

        fetchAeneasScript = pkgs.writeShellApplication {
          name = "sprinkler-fetch-aeneas";
          runtimeInputs = [ pkgs.curl pkgs.gnutar pkgs.gzip pkgs.coreutils ];
          text = ''
            set -euo pipefail
            TAG="${aeneasReleaseTag}"
            OS="$(uname -s)"
            ARCH="$(uname -m)"
            case "$OS/$ARCH" in
              Darwin/arm64)  ASSET="aeneas-macos-aarch64.tar.gz" ;;
              Linux/x86_64)  ASSET="aeneas-linux-x86_64.tar.gz" ;;
              *)
                echo "No prebuilt Aeneas tarball for $OS/$ARCH." >&2
                echo "Use 'nix develop .#aeneas' to build Charon + Aeneas from source." >&2
                exit 1
                ;;
            esac
            DEST="''${XDG_CACHE_HOME:-$HOME/.cache}/sprinkler/aeneas/$TAG"
            if [ -x "$DEST/aeneas" ] && [ -x "$DEST/charon" ]; then
              echo "Already cached: $DEST"
              exit 0
            fi
            mkdir -p "$DEST"
            URL="https://github.com/AeneasVerif/aeneas/releases/download/$TAG/$ASSET"
            echo "Downloading $URL -> $DEST ..."
            curl -fsSL "$URL" | tar -xzf - -C "$DEST"
            echo "Installed prebuilt Charon + Aeneas in $DEST"
          '';
        };
      in
      {
        packages.default = pkgs.rustPlatform.buildRustPackage {
          pname = "sprinkler";
          version = "0.2.0";
          src = self;
          cargoLock.lockFile = ./Cargo.lock;
          cargoBuildFlags = [ "-p" "sprinkler" ];
          cargoTestFlags = [ "--workspace" "--" "--test-threads=1" ];
        };

        # Fast, portable shell for building, testing, and verifying Lean 4 proofs.
        devShells.default = pkgs.mkShell {
          name = "sprinkler-dev";
          packages = [
            pkgs.rustc
            pkgs.cargo
            pkgs.clippy
            pkgs.rustfmt
            pkgs.elan
            pkgs.git
            pkgs.curl
            pkgs.jq
            fetchAeneasScript
          ];

          shellHook = ''
            export SPRINKLER_AENEAS_TAG="${aeneasReleaseTag}"
            CACHE_BIN="''${XDG_CACHE_HOME:-$HOME/.cache}/sprinkler/aeneas/${aeneasReleaseTag}"
            if [ -d "$CACHE_BIN" ]; then
              export PATH="$CACHE_BIN:$PATH"
            fi
          '';
        };

        # Full source-built Nix shell including pinned Charon + Aeneas from upstream flake.
        devShells.aeneas = pkgs.mkShell {
          name = "sprinkler-aeneas";
          packages = [
            pkgs.rustc
            pkgs.cargo
            pkgs.clippy
            pkgs.rustfmt
            pkgs.elan
            pkgs.git
            aeneas.packages.${system}.aeneas
            aeneas.packages.${system}.charon
          ];
        };
      });
}
