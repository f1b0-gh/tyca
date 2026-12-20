# Sourced by the public verifier and its tests. Compile only the independent
# specification, using a fresh module path and the repository's Lean pin.
build_gate() (
    local out=$1 m
    cd "$root/lean"
    export LEAN_PATH="$out"
    for m in Refit Analysis Projection Completions Document Named Bindings Warranted Work Reports Research ImportCsv Diagnostics Calibrated Nominal Schema Margins EdgeOrder Release Gate CertifiedSearch; do
        lean -o "$out/$m.olean" "$m.lean" || exit 1
    done
)

check_gate() (
    local modules=$1 request=$2 record=$3 dest=$4
    cd "$root"
    export LEAN_PATH="$modules" TYCA_REQUEST="$request" TYCA_RECORD="$record" TYCA_VALIDATED="$dest"
    lean -s131072 lean/Kernel.lean >"$dest.log" 2>&1 || {
        grep -m1 'error' "$dest.log" | cut -c1-220 >&2 || true
        echo 'No certified report. Lean rejected the pair or exhausted resources.' >&2
        exit 1
    }
    grep -Fxq "'accepted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$dest.log" || exit 1
    test -s "$dest"
)
