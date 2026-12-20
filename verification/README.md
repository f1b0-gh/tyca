# What Lean checks

Three checks answer different questions. Aeneas connects selected Rust functions to specifications. Lean theorems establish what follows from the mathematical model. An independent Lean checker binds a reported result to a separately supplied request. A report that passes all applicable checks still depends on the data, field declarations and policy supplied by the researcher.

The [evidence index](../spec/claims.tsv) links each operation and extracted core function to its assumptions, tests, proof scope and remaining obligations. A proved entry applies only to its stated function. A conditional entry also requires the listed numerical or representation hypotheses. The public operations carry empirical status until verified end to end. Run `uv run --locked scripts/check-claims.py` to check the index against the source trees. That command checks references, while the suites below run the tests and proofs.

## Extracted Rust

The [production core](../rust/core/src/lib.rs) is a dependency-free Rust library called from the CLI and Python through the [analysis crate](../rust/tyca/src/lib.rs). Charon extracts the core and Aeneas translates it into Lean. The proofs for all 20 public functions use total postconditions on the [generated code](../lean/TycaRust/Code/Funs.lean). A failing computation cannot satisfy them.

| Rust primitive | Checked statement | Where the result is used |
|---|---|---|
| `status_code` | [All count and regime codes](../lean/Refinement/Score.lean), including invalid ones, agree with a Lean truth table. | Field status after selection |
| `intersection_count` | [The loop](../lean/Refinement/Score.lean) terminates. For equal lengths it counts positions where both masks are true. For different lengths it returns no count. | Numerator of consistency and coverage |
| `meets` | [The widened products](../lean/Refinement/Score.lean) implement the inclusive rational comparison with validity checks for all inputs. | Scores, search, fit, inference and refit witnesses |
| `row_interval` | [For offsets with absolute value at most 2⁸⁰](../lean/Refinement/Refit.lean), the returned switch and both intervals agree with the [refit theory](../lean/Refit.lean). `row_exact` relates membership to admissibility and the target label at every integer pivot. | Every row in a marginal refit |
| `field_code` | [The loop](../lean/Refinement/Inference.lean) computes the maximum input code. With the declared encoding, outside takes precedence over unknown and unknown over observed. | Per-case field selection |
| `column_mask` | [The ordered projection](../lean/Refinement/Columns.lean) packs exactly the selected bits, rejecting out-of-range indices or more than 64 selections. | Observed ones, missing cells and outside cells, with the outcome last |
| `same_name`, `name_index` | [Exact byte equality and first match](../lean/Refinement/Boundary.lean), including length differences and absence. `lookup` combines the two given the ordered comparison flags. | Field, design and history lookups |
| `charge` | [Subtraction](../lean/Refinement/Boundary.lean) succeeds precisely when the cost fits the balance. | Work budgets |
| `combination_pivot` | [Reverse scan](../lean/Refinement/Boundary.lean) finds the rightmost index that leaves room for the suffix or establishes exhaustion. | Cover traversal |
| `minimal` | [The scan](../lean/Refinement/Inference.lean) accepts a passing candidate exactly when the supplied flags contain no successful generalisation. | Multi-valued and fuzzy search |
| `fuzzy_mass` | [The three widened products](../lean/Refinement/Inference.lean) equal w min(x,y), wx and wy for every u32 triple. | Per-case weighted numerators and denominators |
| `decision_code` | [The classifier](../lean/Refinement/Inference.lean) implements the applicability, support and extremal-test cases. | Independent binary completion inference, including projected nominal predicates |
| `assess_bounds` | [The composed Rust operation](../lean/Refinement/Decision.lean) checks both rational comparisons and returns the warranted verdict given the exact count pairs, support range and valid policy. | Supported and unsupported binary inference |
| `previous_assignment` | [Following the Rust step](../lean/Refinement/Enumeration.lean) from any u64 mask visits each submask once in decreasing order, including zero. | Binary term search and disjunctive inference |
| `classify_assignments` | [The Rust disjunction search](../lean/Refinement/Disjunction.lean) checks terms under one common assignment and supplies representatives of every possible answer when it succeeds. | Independent inference for empty and multi-term rules |
| `reconstruct` | [The neighbourhood loop](../lean/Refinement/Reconstruct.lean) finds the unique offset satisfying every supplied equation or rejects an empty, inconsistent or out-of-range neighbourhood. | Every nonpivot refit cell |
| `edges_agree` | [The two loops](../lean/Refinement/Edges.lean) check every signed sum against the corresponding entry in the flat release. Short, extra and inconsistent arrays fail. | Validation of the entire reconstructed base before refitting |
| `evidence` | [The scan](../lean/Refinement/Scan.lean) and [composition](../lean/Refinement/Bytes.lean) derive counts and the decision for any suffix and policy, including errors. | Named inference and the compact format |
| `decide_bytes` | [The full function](../lean/Refinement/Bytes.lean) satisfies [the specification](../lean/Wire.lean) on every byte slice, including truncated and malformed messages. | [Compact input](../spec/wire-v1.md) in Rust, the CLI and Python |

For TYCA, [`field_masks`](../lean/Refinement/Columns.lean) combines the three Rust projections. On the declared row it recovers eligibility, observation, condition bits and outcome. [`accepts_mask`](../lean/Fields.lean) connects the bitwise term test to the list semantics. [`population_counts`](../lean/Refinement/Population.lean) identifies the intersection with successful matches and the true positions in each population mask with the consistency and coverage denominators. Both population masks must represent the same ordered complete cases. `score_for_rule` relates the extracted comparison and the minimum support guard to the direct field-level test.

[The path bound](../lean/Margins.lean) follows by induction from unsigned edge totals. [`reconstruct_cube`](../lean/Refinement/Cube.lean) still takes an indexing hypothesis for the local reconstruction calls. The production path checks the completed array independently. [`edge_index` and `layout_unique`](../lean/EdgeOrder.lean) establish that every mathematical edge occurs exactly once in the flat order. [`checked_parameters`](../lean/Refinement/Edges.lean) establishes that for a base of length 2ⁿ with a zero pivot, a successful Rust check characterises **all** signed tables with the released margins by one integer. It assumes no indexing property of the code that proposed the base. The row check then imposes retention bounds and labels.

## From evidence to an inference

[Analysis.lean](../lean/Analysis.lean) defines field membership, scores, exhaustive term and cover tests, case contributions, sufficiency, extension, witnesses and adaptive queries independently of the Rust data structures. In [Completions.lean](../lean/Completions.lean), a compatible dataset keeps the same ordered IDs and measured bits. Each unknown cell becomes one binary value, shared by all occurrences of its condition. This model applies to the eligible field after projection.

1. `feasible_iff` proves that every feasible sequence of successes, failures and nonmatches comes from a compatible dataset and conversely. `counts_eq` connects those contributions to the direct count of matches and successes.
2. `support_exact` proves that the least and greatest support are both attained. `attained` and `sharp` give feasible lower and upper margins for every legal cutoff. `margin_iff` connects their signs to the consistency test.
3. [`classify_datasets`](../lean/Refinement/Inference.lean) connects the extracted decision to [`Warrants`](../lean/Warrant.lean) on the compatible datasets. With guaranteed support, proved means all pass, refuted means all fail, and underdetermined gives datasets on both sides. `diagnose_support` distinguishes a population that can never meet support from one in which some completions meet it and others do not.
4. [`counts_exact`](../lean/Wire.lean) proves that the byte filters count exactly the support extrema and the two attainable endpoint pairs. [`decide_observations`](../lean/Refinement/Stream.lean) composes those facts with the comparisons and support checks. [`decide_bytes_refines`](../lean/Refinement/Bytes.lean) includes header decoding, validation and the outside-domain case. It takes no assumption about the input. [`answer_unique`](../lean/Unique.lean) independently excludes a second admissible answer for any input.
5. For a named study, [`projects`](../lean/Projection.lean) checks the ordered outcomes and each case's possible contributions against the original rule. [`projection_exact`](../lean/Wire.lean) transports every attainable pair of counts in both directions. [`evidence_for_rule`](../lean/Refinement/Bytes.lean) therefore needs an eligible field, a valid policy and a successful projection check. The named caller may use the full u32 cutoff and u64 support widths.

The marginal refit uses a different completion model. The bridge `combine_exact` proves the intersection criterion for represented row intervals given the row relation. It assumes correct offsets and indexing.

## What the researcher can still learn

Suppose the same s cases match in all completions. Let L and H be the least and greatest number of successful matches, and let T be the ceiling of sp/q. Assume sufficient support and independent binary measurements.

* [`fixed_interval`](../lean/Threshold.lean) and [`evidence_interval`](../lean/Refinement/Interval.lean) identify every attainable count pair from the Rust endpoints on a checked projection. The possible scores are exactly L/s, (L+1)/s, …, H/s.
* [`crossing`](../lean/Identification.lean) proves the claim remains open exactly when L < T ≤ H. The difference H − L counts the unknown outcomes of certain matches.
* [`stopping_rule`](../lean/Threshold.lean) proves that T − L observed successes prove the claim and H − T + 1 failures refute it. [`exact_questions`](../lean/Identification.lean) gives the optimal worst case of H − L **individual** outcome measurements in the open case. One yes/no question about the total would suffice if allowed.

These are mathematical results for a specified question class. The Rust planner's indexing of questions and its general decision trees for unknown matches remain separate obligations.

[Evidence.lean](../lean/Evidence.lean) proves that a decisive verdict persists when new evidence restricts the compatible datasets to a nonempty subset with the same question. Its five-case example proves exactly which scores are attainable. It also proves a minimum of one aggregate answer versus two individual answers in the worst case.

[Weighted.lean](../lean/Weighted.lean) proves that a case of weight zero leaves all weighted totals unchanged and unit weights recover standard scoring. It bounds both numerators by their denominators and characterises a zero consistency denominator. Given binary rule membership, outcome and weight, the three sums reduce to masked counts multiplied by 10¹². The reduction assumes binary rule membership as an input.

## Checking a particular report

`scripts/tyca-verified REQUEST` runs Rust with `--retain-input` and holds the proposed answer in a private directory. `scripts/tyca-verified --check REQUEST RECORD` accepts an existing record without running Rust. Both use a fresh Lean build with the repository pin. Neither command publishes unchecked bytes on standard output.

1. [Kernel.lean](../lean/Kernel.lean) reads both UTF-8 files once, checks the byte round trip and passes their contents as literal strings. Input never becomes Lean source. An evaluator can reject early. Publication requires a kernel-checked declaration of `Gate.Accepted q a` and an axiom check.
2. [Document.lean](../lean/Document.lean) decodes both strings, rejecting duplicate members, malformed escapes and trailing data. [Gate.bound](../lean/Gate.lean) requires a successfully decoded record whose request equals the caller's decoded request. A jointly substituted request and result cannot establish that equality against a different original.
3. [Schema](../lean/Schema.lean), [named projections](../lean/Named.lean), [report checks](../lean/Reports.lean) and [work accounting](../lean/Work.lean) interpret the request and verify its answer. The specialised checks cover [CSV](../lean/ImportCsv.lean), [audits](../lean/Diagnostics.lean), [fuzzy values](../lean/Calibrated.lean), [nominal levels](../lean/Nominal.lean), [measurement strategies and event histories](../lean/Research.lean) and [refit releases](../lean/Release.lean).
4. The command returns the bytes read and validated by Lean. It discards the candidate and build directory on exit. Save the original request independently of the result for later checking.

Four general consequences apply to arbitrary accepted strings.

* [`Gate.inference`](../lean/Gate.lean) relates the actual binary decision to all compatible completions of the named field. With guaranteed support, proved means every completion passes, refuted means every completion fails and underdetermined supplies completions on both sides. A target containing an inapplicable case and the two support diagnostics remain distinct.
* [`Gate.optimum`](../lean/Gate.lean) links a fit or successful observed cover to a feasible sublist of the recomputed primes. [`optimal_iff` and `optimal_cost`](../lean/Analysis.lean) exclude every cheaper sublist, including both tie-breaks.
* [`Gate.exhaustive`](../lean/CertifiedSearch.lean) characterises the binary search result in both directions. Every listed term passes without a passing proper generalisation. Every candidate satisfying those conditions is present. The case, truth-table and candidate charges fit the original budget.
* [`Gate.history`](../lean/Temporal.lean) binds the input events, unique IDs, checked budget, initial and final findings and every decoded step to one replay. The following results apply to this replay.

The remaining report checks are executable specifications evaluated on each transaction. The [evidence index](../spec/claims.tsv) separately records which Rust functions have an implementation proof. The public Rust calls still carry empirical status.

`scripts/verify.sh reports` checks that index, runs the kernel on all 19 operations and exercises rejected inputs. [The mutation harness](../scripts/Mutations.lean) deletes object members and array entries, inserts unexpected members and replaces each scalar in turn. These mutations exercise the evaluator. Separate file-level tests cover a different original request, a forged count, an unfunded search and invalid UTF-8.

## Investigation histories

[`Research.event_sound`](../lean/Temporal.lean) proves that each step has the warranted finding after the event. An announcement is marked justified exactly when the preceding evidence warrants it. The meaning of each finding uses [compatible datasets](../lean/Warranted.lean), including the two support diagnostics and a separate applicability check. `prefix_run` splits a successful replay at any point. `no_hindsight` proves that different continuations cannot change earlier steps.

At any point, `live_ids` proves that the active IDs are exactly the observations and corrections that no later event up to that point has withdrawn or replaced. Each appears once. Withdrawing a correction cannot revive an earlier observation. The model draws no extra information from the researcher's choice of which cell to measure.

For an [explanation](../examples/withdrawals.json), `all_withdrawals` covers every selection of live IDs. `scenarios_exact` characterises the rows by partitions of those observations. `scenario_sound` connects each row to the warranted finding after restoring the specified cells to unknown. `support_exactly` and `withdrawal_exactly` characterise both flags by comparison with every proper subset. The proof uses the [Lean event semantics](../lean/Research.lean). It assumes the initial data and supplied chronology. It cannot authenticate either.

The Rust producer uses subsets represented by bit masks. Lean enumerates partitions independently. These are proofs about accepted reports. The Rust event loop and subset algorithm have [regression and exhaustive small-case tests](../rust/tyca/tests/temporal.rs) and remain outside the extracted Rust core.

### Optional DyLean integration

Run `scripts/verify.sh dylean` to fetch the [pinned DyLean source](https://github.com/BobDyLean/dylean/tree/5c4f38e89e91b2da34db61cf3875c7b08977e52f), build `DY.Trace.Basic` with the project’s Lean toolchain and check [the bridge](DyLean.lean). `HistoryTrace.checked_prefix` takes the decoded events from an accepted request and proves that every earlier DyLean trace replays to the corresponding prefix of the accepted steps. `common_prefix` covers two continuations of a shared trace. The normal checker uses the local model and requires no DyLean installation.

## Reproduce from the workspace root

On x86-64 Linux, use rustup, elan, Git, curl, jq, ripgrep, Bash and the usual build tools. Allow several GB for dependencies. The first step downloads the paired Charon and Aeneas [release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.20-ab0f217). The archive, extracted binaries and Lean dependency manifest are checked against the [pinned toolchain](toolchain.env) and [digests](tools.sha256). The rebuilt backend uses the Git revisions recorded in the project manifest. Choose a new directory for the reusable tools.

```sh
rustup toolchain install nightly-2026-11-25 --profile minimal --component rustc-dev,llvm-tools,rust-src
elan toolchain install leanprover/lean4:v4.37.1
export TYCA_TOOLS="$HOME/.cache/tyca-aeneas-ab0f217-lean4371"
mkdir -p "$(dirname "$TYCA_TOOLS")"
scripts/prepare-tools.sh "$TYCA_TOOLS"
scripts/verify-lean.sh --mutation
```

The archive ships a Lean 4.36 backend. Preparation discards its compiled modules, applies the declaration lookup change from [Aeneas PR 1670](https://github.com/AeneasVerif/aeneas/pull/1670) and rebuilds the backend with [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) and [Mathlib 4.37.1](lake-manifest.json). Preparation also leaves the upstream `AeneasMeta.Async.Test` stress tests out of the import tree. The asynchronous tactic implementation and its helper tactics remain in the build. The [second digest list](backend.sha256) covers the edited inputs and original extraction binaries. Use a fresh tools directory when upgrading.

On later runs, set the same `TYCA_TOOLS` and run only the verification command. It regenerates and diffs both translation files, checks the refinement modules and builds the independent specifications. It checks printed axiom lists of named theorems against `propext`, `Classical.choice` and `Quot.sound`. The mutation step re-extracts a private copy with a strict threshold and requires the original scoring proof to fail. Temporary build directories are printed and removed on exit.

For the whole suite, also install uv and a current stable Rust toolchain with rustfmt and Clippy. Run `scripts/verify.sh`. With no `TYCA_TOOLS` it prepares and removes a temporary copy of the extraction tools. `scripts/verify.sh wheel` builds the Python wheel and compares it with the release CLI.

After intentional Rust core changes, run `scripts/extract.sh --write`, inspect the generated differences and run verification again. The default `--check` mode leaves the checked-in files untouched. Run the [Rust and report checks](../USAGE.md) separately.

## Boundaries

The proof depends on the correctness of the Rust translation and Aeneas library models for scalars, slices, loops and results, as well as Lean's kernel. It concerns source semantics. Native compilation and actual execution are outside the proof. The tool hashes support reproducibility and assume the prepared dependencies are trusted.

The public document theorems start from Lean strings. The trusted path includes the local Lean installation, kernel, literal construction, file I/O, UTF-8 transport and shell that releases the checked bytes. Independent certification requires no assumption that Serde, Rust name resolution, budgeted traversal or report serialization always produce a correct result. A producer bug may still prevent certification. The proofs do not establish that every valid input succeeds, that every Rust rejection is correct or that all producer implementations are equivalent. The ordinary CLI and Python API do not invoke the gate.

A valid certificate establishes the stated result for the supplied evidence and assumptions. It cannot establish representativeness, construct validity or causality. Resource exhaustion gives no evidence about the scientific claim.
