#!/usr/bin/env bash
# Re-extract `crates/sprinkler-core` to Lean 4 under `formal/SprinklerCore/` via Charon + Aeneas.
#
# Resolution order for `charon` and `aeneas`:
#   1. CHARON_BIN / AENEAS_BIN environment variables
#   2. `charon` / `aeneas` in PATH (e.g. inside `nix develop .#aeneas`)
#   3. Cached prebuilt release in `${XDG_CACHE_HOME:-$HOME/.cache}/sprinkler/aeneas/<tag>/`
#      (install via `sprinkler-fetch-aeneas` inside `nix develop`)
#
# Requires the matching rustup nightly toolchain (default: nightly-2026-11-25,
# override via CHARON_RUST_TOOLCHAIN) unless charon was built with an embedded toolchain.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
AENEAS_TAG="${SPRINKLER_AENEAS_TAG:-nightly-2026.12.08-0a8562f}"
CACHE_DIR="${XDG_CACHE_HOME:-$HOME/.cache}/sprinkler/aeneas/$AENEAS_TAG"

if [ -z "${CHARON_BIN:-}" ]; then
  if command -v charon >/dev/null 2>&1; then
    CHARON_BIN="$(command -v charon)"
  elif [ -x "$CACHE_DIR/charon" ]; then
    CHARON_BIN="$CACHE_DIR/charon"
  else
    echo "error: charon not found. Run 'sprinkler-fetch-aeneas' (inside 'nix develop') or set CHARON_BIN." >&2
    exit 1
  fi
fi

if [ -z "${AENEAS_BIN:-}" ]; then
  if command -v aeneas >/dev/null 2>&1; then
    AENEAS_BIN="$(command -v aeneas)"
  elif [ -x "$CACHE_DIR/aeneas" ]; then
    AENEAS_BIN="$CACHE_DIR/aeneas"
  else
    echo "error: aeneas not found. Run 'sprinkler-fetch-aeneas' (inside 'nix develop') or set AENEAS_BIN." >&2
    exit 1
  fi
fi

TOOLCHAIN="${CHARON_RUST_TOOLCHAIN:-nightly-2026-11-25}"

OUT_DIR="$ROOT/formal/SprinklerCore"
TMP_DIR="$(mktemp -d)"
TMP_LLBC="$TMP_DIR/sprinkler_core.llbc"
trap 'rm -rf "$TMP_DIR"' EXIT

mkdir -p "$OUT_DIR"

echo "[1/2] Extracting LLBC from crates/sprinkler-core via Charon ($TOOLCHAIN)..."
(
  cd "$ROOT"
  RUSTUP_TOOLCHAIN="$TOOLCHAIN" "$CHARON_BIN" cargo \
    --preset=aeneas \
    --rustc-arg=--cfg=aeneas \
    --dest-file "$TMP_LLBC" \
    -- -p sprinkler-core
)

echo "[2/2] Translating LLBC to Lean 4 via Aeneas into formal/SprinklerCore/..."
"$AENEAS_BIN" -backend lean -split-files -dest "$OUT_DIR" "$TMP_LLBC"

ls -lh "$OUT_DIR"
