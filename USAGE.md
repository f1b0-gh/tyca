# Working with TYCA and DTYCA

Run commands from the repository root. Every request names one operation with `op`. A successful response contains `request` and `report`. The latter has a matching `op` and a `result`. A failed computation exits with an error.

## Try the examples

With Rust and Cargo installed, run any of the following commands.

```sh
cargo run --locked -q -p tyca -- examples/panel.json
cargo run --locked -q -p tyca -- examples/infer.json
cargo run --locked -q -p tyca -- examples/design.json
cargo run --locked -q -p tyca -- examples/refit.json
cargo run --locked -q -p tyca -- examples/history.json
```

In the grant example, look at `report.result.cover` and `report.result.score.field` together. The rule drops the vote condition, but the original population stays in the report. [Compare the wider claim](docs/science.md#which-applications-count) or [check the timing of an announcement](docs/science.md#was-the-conclusion-justified-at-the-time).

## Binary studies

Start with [the five-case panel](examples/panel.json). The study specifies a version, ordered conditions, an outcome, and cases with unique IDs. Each column has a name, regime and declaration source. Case values follow study order. Literals follow the separate `field` order.

| Symbol | In observations | In a binary term |
|---|---|---|
| `0` | Observed absence | Requires absence |
| `1` | Observed presence | Requires presence |
| `?` | Applicable and unknown | Invalid |
| `!` | Outside the domain | Invalid |
| `-` | Invalid | No constraint on this value |

A term is a conjunction. A list of terms is a disjunction. For field `["A","B"]` the rule `["1-","-0"]` means A or absence of B. A case outside B's domain stays outside even for `"1-"`. Scope `eligible` limits the question to the intersection of the declared domains. Scope `all` requires applicability throughout the population.

The policy gives a fraction `numerator/denominator` and positive `min_support`. On complete eligible rows, consistency divides successful matches by matches. Coverage divides successful matches by positive outcomes. The threshold is inclusive. A support failure leaves the pass indicator undefined. Inference considers compatible completions of eligible unknowns. It distinguishes insufficient and uncertain support from a supported verdict of proved, refuted or underdetermined. Inapplicability is a separate outcome.

## Operations

| Request | What to check in the result |
|---|---|
| `inspect`, [`import_csv`](examples/import.json) | Required columns, regimes, overlapping applicability, reasons for exclusion and missing values |
| [`score`](examples/minaret.json), [`audit`](examples/morbidity.json) | Exact counts, declared eligibility, leave-one-out and add-back effects |
| `search`, `cover`, [`fit`](examples/panel.json) | All minimal passing terms, an exact observed cover at unit cutoff, or a full supported truth-table fit |
| [`certify`](examples/inus.json) | Sufficient conditions, counterexamples and literal-deletion witnesses |
| [`infer`](examples/infer.json), [`extend`](examples/extend.json), [`register`](examples/register.json) | Attainable bounds, target population and directional group comparisons |
| [`design`](examples/design.json), [`history`](examples/history.json) | Minimum worst-case questions and whether each announcement was justified at the time |
| [`mv`](examples/mv.json), `mv_search`, [`recode`](examples/recode.json) | Level domains, structural zeros and shared alternatives for each raw value |
| [`fuzzy`](examples/fuzzy.json), `fuzzy_search` | Standard and weighted scores, threshold crossings and order inversions |
| [`refit`](examples/refit.json) | Which full tables satisfy the released margins and which count comparisons resolve the claim |

`fit` requires every configuration to meet minimum support. `cover` uses the observed positives. Both minimise term count, then total literals, then lexical order. The [search implementation](rust/tyca/src/search.rs) and [independent specification](lean/Analysis.lean) give the precise criteria. Use these commands for the five operations without a standalone file.

```sh
jq '{op:"inspect",problem}' examples/panel.json | cargo run --locked -q -p tyca
jq '{op:"search",problem,budget:100000}' examples/panel.json | cargo run --locked -q -p tyca
jq '{op:"cover",problem,budget:100000}' examples/inus.json | cargo run --locked -q -p tyca
jq '{op:"mv_search",problem,budget:100000}' examples/mv.json | cargo run --locked -q -p tyca
jq '{op:"fuzzy_search",problem,budget:100000}' examples/fuzzy.json | cargo run --locked -q -p tyca
```

## Replay and certification

To have Lean check a result, install the pinned toolchain with elan. The first verifier command produces a checked record. The second checks that record against the original request.

```sh
elan toolchain install "$(cat lean-toolchain)"
scripts/tyca-verified examples/infer.json > answer.json
scripts/tyca-verified --check examples/infer.json answer.json
```

The verifier prints the checked record only on success. A rejected record or an exhausted verifier gives no scientific verdict. See [what Lean checks](verification/README.md#checking-a-particular-report).

`cargo run --locked -q -p tyca -- --check answer.json` recomputes the embedded request. Use `--retain-input` when producing a record for external checking. `scripts/tyca-verified REQUEST` does this automatically. Its `--check REQUEST RECORD` mode reads a separate original request. It requires the same decoded JSON including member order. Whitespace outside strings and equivalent escapes may differ. Reordering keys or adding defaults can invalidate the binding. Keep the original file. A single `-` may stand for standard input.

The CLI caps requests at 16 MiB and saved records at 128 MiB. A field takes 1–63 binary columns. Exhaustive search is limited to 12 columns and branching designs to 12 relevant unknown cells. Fuzzy values are decimal strings with at most six fractional digits. Search and design budgets count specified work, independently of time and memory. Lean may need exponential work. A resource failure cannot certify a result.

## Python

Use uv to build the native PyO3 extension and install the pinned Pydantic environment.

```sh
uv sync --locked
uv run --locked python - <<'PY'
from pathlib import Path
import tyca

record = tyca.run(Path("examples/infer.json").read_bytes())
print(record.model_dump_json(indent=2))
tyca.replay(record)
PY
```

For a compact binary decision, see [wire v1](spec/wire-v1.md). For the proof dependencies and checks, see [verification](verification/README.md).
