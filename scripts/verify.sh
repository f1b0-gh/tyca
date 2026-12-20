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
    wheel) scripts/check-wheel.sh ;;
    lean) check_extraction ;;
    all) check_rust; scripts/check-wheel.sh; check_reports; check_extraction ;;
    *) echo 'Usage: scripts/verify.sh [rust|reports|boundary|wheel|lean|all]' >&2; exit 2 ;;
esac
echo "Passed $mode checks"
