#!/usr/bin/env bash
# Run the public checks from any directory.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
source verification/toolchain.env
mode=${1:-all}
stage=$(mktemp -d "${TMPDIR:-/tmp}/tyca-suite.XXXXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
echo "Check directory $stage" >&2
export TMPDIR="$stage"
export UV_PROJECT_ENVIRONMENT="$stage/papers"
export PYTHONDONTWRITEBYTECODE=1

check_rust() {
    cargo fmt --all --check
    cargo clippy --locked -p tyca -p tyca-core -p tyca-python --all-targets --no-deps -- -D warnings
    cargo test --locked -p tyca -p tyca-core
    cargo "+$RUSTUP_TOOLCHAIN" test --locked --release -p tyca -p tyca-core
    RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps -p tyca -p tyca-core
}
check_reports() {
    uv sync --locked --no-install-project --no-dev
    uv run --no-sync scripts/check-claims.py
    scripts/check-boundary.sh
}
check_dylean() {
    source scripts/verified-lib.sh
    export ELAN_TOOLCHAIN="$LEAN_TOOLCHAIN"
    local dy="$stage/dylean" modules="$stage/modules"
    git init -q "$dy"
    git -C "$dy" fetch -q --no-tags --depth=1 https://github.com/BobDyLean/dylean.git "$DYLEAN_REV"
    git -C "$dy" checkout -q --detach FETCH_HEAD
    test "$(git -C "$dy" rev-parse HEAD)" = "$DYLEAN_REV"
    (cd "$dy" && env -u LEAN_PATH lake build DY.Trace.Basic)
    mkdir "$modules"
    build_gate "$modules" >"$stage/build.log" || { tail -n 10 "$stage/build.log" >&2; exit 1; }
    LEAN_PATH="$modules" lean -o "$modules/Temporal.olean" lean/Temporal.lean
    LEAN_PATH="$modules:$dy/.lake/build/lib/lean" lean verification/DyLean.lean | tee "$stage/trace.log"
    for name in replay_prefix common_prefix checked_prefix; do
        grep -Fxq "'HistoryTrace.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$stage/trace.log"
    done
}
check_extraction() {
    if [[ -z ${TYCA_TOOLS:-} ]]; then
        export TYCA_TOOLS="$stage/tools"
        scripts/prepare-tools.sh "$TYCA_TOOLS"
    fi
    scripts/verify-lean.sh --mutation
}
case "$mode" in
    rust) check_rust ;;
    reports|boundary) check_reports ;;
    dylean) check_dylean ;;
    wheel) scripts/check-wheel.sh ;;
    lean) check_extraction ;;
    all) check_rust; scripts/check-wheel.sh; check_reports; check_extraction ;;
    *) echo 'Usage: scripts/verify.sh [rust|reports|boundary|wheel|lean|dylean|all]' >&2; exit 2 ;;
esac
echo "Passed $mode checks"
