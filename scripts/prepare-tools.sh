#!/usr/bin/env bash
# Prepare a dedicated, reusable checkout. Never replace an existing directory.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/verification/toolchain.env"
mkdir -- "${1:?Provide a new tools directory}"
tools=$(cd "$1" && pwd)
cd "$tools"
url="https://github.com/AeneasVerif/aeneas/releases/download/$RELEASE/aeneas-linux-x86_64.tar.gz"
curl --fail --location --retry 3 "$url" -o tools.tar.gz
echo "$ARCHIVE_SHA256  tools.tar.gz" | sha256sum --check
tar -xzf tools.tar.gz
rm tools.tar.gz
sha256sum --check "$root/verification/tools.sha256"
cd backends/lean
# The distribution includes Lean 4.36 build products. Rebuild the backend from
# its sources with the project toolchain and the corresponding Mathlib lock.
# See Aeneas PR 1670 for the change to Lean’s declaration API.
rm -rf -- .lake
printf "%s\n" "$LEAN_TOOLCHAIN" > lean-toolchain
sed -i "s/@ \"v4.36.0\"/@ \"${LEAN_TOOLCHAIN##*:}\"/" lakefile.lean
sed -i '/let env ← getEnv$/d;s/let decl := env.constants.find! n/let decl ← getConstInfo n/' AeneasMeta/Utils.lean
# Leave the upstream synthetic async stress test out of the imported library.
sed -i '/^public import AeneasMeta\.Async\.Test$/d' AeneasMeta/Async.lean
cp "$root/verification/lake-manifest.json" lake-manifest.json
(cd "$tools" && sha256sum --check "$root/verification/backend.sha256")
test "$(cat lean-toolchain)" = "$LEAN_TOOLCHAIN"
# Only pinned commits are fetched. Avoid cloning Mathlib's whole history.
jq -r '.packages[] | [.name,.rev,.url] | @tsv' lake-manifest.json |
    xargs -P 4 -n 3 bash -ec '
        pkg=.lake/packages/$1
        git init -q "$pkg"
        git -C "$pkg" remote add origin "$3"
        git -C "$pkg" -c http.version=HTTP/1.1 fetch -q --depth=1 origin "$2"
        git -C "$pkg" checkout -q --detach FETCH_HEAD
        test "$(git -C "$pkg" rev-parse HEAD)" = "$2"
    ' fetch
export MATHLIB_CACHE_DIR="$tools/cache"
imports=$(rg --no-filename '^(public |private |meta )*import Mathlib' Aeneas AeneasMeta |
    grep -oE 'Mathlib[.A-Za-z0-9_]+' | sort -u)
mapfile -t modules <<< "$imports"
lake exe cache get "${modules[@]}"
export CI=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lake build Aeneas
printf 'Prepared %s\n' "$tools"
