#!/usr/bin/env bash
# Regeneration is isolated from the checked-in translations until comparison.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/verification/toolchain.env"
export RUSTUP_TOOLCHAIN
tools=$(cd "${TYCA_TOOLS:?Set TYCA_TOOLS to the extracted release directory}" && pwd)
(cd "$tools" && sha256sum --check "$root/verification/backend.sha256")
stage=$(mktemp -d "${TMPDIR:-/tmp}/tyca-extract.XXXXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
echo "Extraction directory $stage" >&2
export CARGO_TARGET_DIR="$stage/target" PATH="$tools:$PATH"
mkdir "$stage/lean"
(cd "$root/rust/core" && "$tools/charon" cargo --preset=aeneas --sysroot default \
    --dest-file="$stage/tyca_core.llbc")
"$tools/aeneas" -backend lean "$stage/tyca_core.llbc" -dest "$stage/lean" \
    -subdir /TycaRust/Code -split-files -namespace TycaRust
src="$stage/lean/TycaRust/Code"
dst="$root/lean/TycaRust/Code"
test "$(find "$src" -type f | wc -l)" = 2
for f in Types Funs; do test -s "$src/$f.lean"; done
if grep -Erw 'sorry|admit|axiom|opaque' "$src"; then exit 1; fi
case "${1:---check}" in
    --check) diff -ru "$dst" "$src" ;;
    --write) mkdir -p "$dst"; cp "$src/Types.lean" "$src/Funs.lean" "$dst/"; diff -ru "$dst" "$src" ;;
    *) echo 'Usage: scripts/extract.sh [--check|--write]' >&2; exit 2 ;;
esac
