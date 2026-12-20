#!/usr/bin/env bash
# Exercise each operation, then test direct file verification with no producer.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
source scripts/verified-lib.sh
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
stage=$(mktemp -d "${TMPDIR:-/tmp}/tyca-boundary-test.XXXXXXXXXX")
stage=$(cd "$stage" && pwd)
trap 'rm -rf -- "$stage"' EXIT
echo "Boundary checks in $stage" >&2
mkdir "$stage/modules"
build_gate "$stage/modules" >"$stage/build.log" || { tail -n 10 "$stage/build.log" >&2; exit 1; }
LEAN_PATH="$stage/modules" lean lean/Temporal.lean | tee "$stage/temporal.log"
for name in Gate.history Research.prefix_run Research.no_hindsight Research.live_ids Research.event_sound \
            Research.scenarios_exact Research.scenario_sound Research.all_withdrawals \
            Research.support_exactly Research.withdrawal_exactly; do
    grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$stage/temporal.log"
done
for file in examples/*.json; do jq -c . "$file" >"$stage/$(basename "$file")"; done
# Derive the remaining public requests without changing any example.
jq -c '{op:"inspect",problem}' examples/panel.json >"$stage/inspect.json"
for pair in search:panel cover:inus mv_search:mv fuzzy_search:fuzzy; do
    jq -c --arg op "${pair%:*}" '{op:$op,problem,budget:100000}' "examples/${pair#*:}.json" >"$stage/${pair%:*}.json"
done
jq -c '.problem.study.cases += [.problem.study.cases[0] | .id = "conflict" | .outcome = "0"]' \
    "$stage/cover.json" >"$stage/impossible.json"
jq -c '.problem.scope = "all" | .problem.study.cases[0].values[0] = "!"' \
    examples/infer.json >"$stage/outside.json"
jq -ac '.problem.field |= reverse | .problem.study.cases[0].id = "séance 🚲"' \
    examples/panel.json >"$stage/unicode.json"
for file in "$stage"/*.json; do
    echo "Checking $(basename "$file")"
    cargo run --locked --quiet -p tyca -- --retain-input "$file" >"$file.record"
    check_gate "$stage/modules" "$file" "$file.record" "$file.valid"
    cmp "$file.record" "$file.valid"
done
LEAN_PATH="$stage/modules" lean -s131072 --run scripts/Mutations.lean "$stage"/*.record
reject() {
    if check_gate "$stage/modules" "$1" "$2" "$stage/rejected" 2>"$stage/failure"; then
        echo 'Unexpectedly accepted a forged or malformed transaction' >&2
        exit 1
    fi
    grep -q 'failed independent validation\|invalid UTF-8' "$stage/failure" || { cat "$stage/failure" >&2; exit 1; }
    test ! -e "$stage/rejected"
}
# The second record is internally consistent, including its substituted request.
jq '.problem.study.cases[0].id = "substituted"' examples/infer.json >"$stage/other"
cargo run --locked --quiet -p tyca -- --retain-input "$stage/other" >"$stage/changed"
reject "$stage/infer.json" "$stage/changed"
jq '.report.result.decision.lower.consistency.hits += 1' "$stage/infer.json.record" >"$stage/changed"
reject "$stage/infer.json" "$stage/changed"
jq '.request.budget = 0' "$stage/search.json.record" >"$stage/changed"
jq '.request' "$stage/changed" >"$stage/other"
reject "$stage/other" "$stage/changed"
for name in infer design history register extend mv recode fuzzy_search panel cover mv_search; do
    jq '.request.budget = 0' "$stage/$name.json.record" >"$stage/changed"
    jq '.request' "$stage/changed" >"$stage/other"
    reject "$stage/other" "$stage/changed"
done
jq '.report.result.steps[4].scenarios |= reverse' "$stage/withdrawals.json.record" >"$stage/changed"
reject "$stage/withdrawals.json" "$stage/changed"
jq '.request.budget = 123' "$stage/withdrawals.json.record" >"$stage/changed"
jq '.request' "$stage/changed" >"$stage/other"
reject "$stage/other" "$stage/changed"
printf '\377' >"$stage/other"
reject "$stage/other" "$stage/infer.json.record"
echo 'Rejected request substitution, altered counts, unfunded search and invalid UTF-8'
