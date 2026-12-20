#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/verification/toolchain.env"
TYCA_TOOLS=$(cd "${TYCA_TOOLS:?Run scripts/prepare-tools.sh first and set TYCA_TOOLS}" && pwd)
export TYCA_TOOLS
stage=$(mktemp -d "${TMPDIR:-/tmp}/tyca-verify.XXXXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
echo "Verification directory $stage" >&2
cd "$root"
test "$(cat lean-toolchain)" = "$LEAN_TOOLCHAIN"
test "$(cat lean/lean-toolchain)" = "$LEAN_TOOLCHAIN"
test "$(cat "$TYCA_TOOLS/backends/lean/lean-toolchain")" = "$LEAN_TOOLCHAIN"
export ELAN_TOOLCHAIN="$LEAN_TOOLCHAIN" CI=1
lean --version
scripts/extract.sh --check
export MATHLIB_CACHE_DIR="$TYCA_TOOLS/cache"
backend=$(cd "$TYCA_TOOLS/backends/lean" && lake env printenv LEAN_PATH)
check_proof() (
    cd "$1/lean"
    out="$2/TycaRust/Code"
    mkdir -p "$out" "$2/Refinement"
    export LEAN_PATH="$2:$backend"
    for m in Types Funs; do lean -o "$out/$m.olean" "TycaRust/Code/$m.lean" || exit 1; done
    lean -o "$2/Refinement/Score.olean" Refinement/Score.lean
)
check_proof "$root" "$stage/ok" | tee "$stage/axioms"
for name in status_code meets intersection; do
    grep -Fxq "'TycaProof.${name}_refines' depends on axioms: [propext, Classical.choice, Quot.sound]" "$stage/axioms"
done
for file in lean/{Warrant,Refit}.lean; do
    echo "Checking $file"
    LEAN_PATH="$stage" lean "+$LEAN_TOOLCHAIN" -R lean -o "$stage/$(basename "$file" .lean).olean" "$file"
done
(cd lean && LEAN_PATH="$stage:$stage/ok:$backend" lean Refinement/Refit.lean) | tee "$stage/refit"
for name in row_interval_refines row_exact combine_exact; do
    grep -Fxq "'TycaProof.${name}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$stage/refit"
done
(cd lean && lean -o "$stage/Analysis.olean" Analysis.lean)
(cd lean && LEAN_PATH="$stage" lean Weighted.lean) | tee "$stage/weighted"
for name in zero_weight unit_weights mass_bounds crisp_reduction; do
    grep -Eq "^'Analysis\.Weighted\.${name}' depends on axioms: \[propext(, Classical.choice)?(, Quot.sound)?\]$" "$stage/weighted"
done
(cd lean && LEAN_PATH="$stage" lean -o "$stage/Completions.olean" Completions.lean) | tee "$stage/completions"
for name in feasible_iff counts_eq support_exact; do
    grep -Eq "^'Analysis\.${name}' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$" "$stage/completions"
done
(cd lean && LEAN_PATH="$stage" lean -o "$stage/Evidence.olean" Evidence.lean) | tee "$stage/evidence"
for name in preserve_decision Study.attainable_scores Study.one_aggregate Study.two_individual; do
    grep -Fq "'Analysis.${name}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$stage/evidence"
done
(cd lean && LEAN_PATH="$stage:$stage/ok:$backend" lean -o "$stage/ok/Refinement/Inference.olean" Refinement/Inference.lean) | tee "$stage/inference"
for name in field_code_refines maximum_iff minimal_refines fuzzy_mass_refines decision_refines \
            classify_iff_warrants classify_observations classify_datasets diagnose_support; do
    grep -Eq "^'TycaProof\.${name}' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$" "$stage/inference"
done
(cd lean && LEAN_PATH="$stage:$stage/ok:$backend" lean -o "$stage/ok/Refinement/Decision.olean" Refinement/Decision.lean) | tee "$stage/decision"
for name in assess_datasets assess_support; do
    grep -Fxq "'TycaProof.${name}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$stage/decision"
done
(
    cd lean
    export LEAN_PATH="$stage"
    for m in Applicability Assignments Projection Wire Unique Margins Threshold Identification \
             Fields EdgeOrder EdgeCheck Document Named Bindings Warranted Release Work Reports Research ImportCsv Diagnostics Calibrated Nominal Schema Gate CertifiedSearch Temporal; do
        lean -o "$stage/$m.olean" "$m.lean"
    done
    export LEAN_PATH="$stage:$stage/ok:$backend"
    for m in Population Enumeration Disjunction Reconstruct Cube Scan Stream Bytes Interval Columns Edges Boundary; do
        echo "Checking Refinement/$m.lean"
        lean -o "$stage/ok/Refinement/$m.olean" "Refinement/$m.lean"
    done
) | tee "$stage/wire"
grep -Fxq "'TycaScope.recoverable_iff' depends on axioms: [propext, Quot.sound]" "$stage/wire"
for name in TycaScope.cutoff_agree_iff Fields.status Fields.accepts_mask Document.paired Named.cover_sound Named.certified_optimum Named.impossible \
            Bindings.inference Bindings.document_warrant Release.direction \
            Gate.bound Gate.inference Gate.optimum Gate.exhaustive Work.exact_budget Work.choose_exact \
            Gate.history Research.prefix_run Research.no_hindsight Research.live_ids Research.event_sound \
            Research.scenarios_exact Research.scenario_sound Research.all_withdrawals \
            Research.support_exactly Research.withdrawal_exactly \
            TycaProof.charge_refines TycaProof.same_name_refines TycaProof.name_index_refines \
            TycaProof.lookup TycaProof.combination_pivot_refines \
            Analysis.optimal_iff Analysis.optimal_cost Refit.edge_index Refit.layout_unique Refit.wire_iff \
            EdgeCheck.exact_totals EdgeCheck.accepted TycaProof.column_mask_refines TycaProof.field_masks \
            TycaProof.edges_agree_refines TycaProof.checked_parameters \
            Analysis.fixed_interval Analysis.Threshold.individual_cost Analysis.Threshold.stopping_rule \
            Wire.projected_interval Wire.unknown_count Wire.required_iff Wire.crossing Wire.exact_questions \
            TycaProof.evidence_interval Wire.decision_unique Wire.answer_unique Refit.offset_bound Refit.compatible_edges TycaProof.reconstruct_cube \
            TycaProof.satisfies_refines TycaProof.classify_assignments_refines \
            TycaProof.population_counts TycaProof.score_for_rule Wire.projection_exact Wire.projected_claim TycaProof.previous_assignment_refines \
            TycaProof.assignment_complete TycaProof.reconstruct_refines TycaProof.tally_refines \
            TycaProof.decide_observations TycaProof.evidence_for_rule TycaProof.evidence_refines \
            TycaProof.decide_bytes_refines; do
    grep -Fxq "'${name}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$stage/wire"
done
if grep -Ew 'sorry|admit|axiom|unsafe|native_decide' lean/*.lean lean/Refinement/*.lean; then
    exit 1
fi
case "${1:-}" in
    '') ;;
    --mutation)
        # Re-extract from a private workspace so no user file can be modified.
        mutant="$stage/mutation"
        mkdir "$mutant"
        cp -R Cargo.toml Cargo.lock rust scripts verification lean-toolchain lean "$mutant/"
        sed -i 's/ >= / > /' "$mutant/rust/core/src/lib.rs"
        "$mutant/scripts/extract.sh" --write
        if check_proof "$mutant" "$stage/bad" > "$stage/rejection" 2>&1; then
            echo "Proof accepted the corrupted cutoff" >&2
            exit 1
        fi
        grep -m1 -E 'Refinement/Score.lean:.*error:' "$stage/rejection"
        echo 'Lean rejected the strict cutoff mutation'
        ;;
    *) echo 'Usage: scripts/verify-lean.sh [--mutation]' >&2; exit 2 ;;
esac
