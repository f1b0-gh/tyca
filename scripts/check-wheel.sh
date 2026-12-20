#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
stage=$(mktemp -d "${TMPDIR:-/tmp}/tyca-wheel.XXXXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
echo "Wheel check directory $stage" >&2
export UV_PROJECT_ENVIRONMENT="$stage/env"
uv sync --locked --no-install-project
uv run --no-sync maturin build --locked --release --out "$stage/dist"
uv pip install --python "$stage/env/bin/python" --no-deps "$stage"/dist/*.whl
cargo build --locked --release -p tyca
target=$(cargo metadata --locked --no-deps --format-version 1 | jq -r .target_directory)
uv run --no-sync python scripts/test-wheel.py "$target/release/tyca"
