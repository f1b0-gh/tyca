# What can we conclude from a configurational rule?

[TYCA and DTYCA](../README.md) · [Run the examples](../USAGE.md) · [Proof inventory](../verification/README.md)

## What this adds to QCA

[Qualitative Comparative Analysis (QCA)](https://www.bookdown.org/dusadrian/QCAbook/truthTable.html) relates combinations of conditions to outcomes. Researchers already use [scope conditions to select comparable cases](https://compasss.org/wp-content/uploads/2023/02/vocabulary.pdf#page=3), [compare groups](https://journal.r-project.org/articles/RJ-2018-031/) and [reason about incomplete evidence](https://ideas.repec.org/p/fri/fribow/fribow00450.html).

A problem arises when a second researcher receives only the simplified rule. The rule can omit a condition that determined who entered the analysis. Even a complete account of how the rule behaves on yes/no inputs can leave that population ambiguous.

| Method | Question in the grant study |
|---|---|
| [Combinational Regularity Analysis (CORA)](https://doi.org/10.1177/08944393241275640) | If we also recorded response times, which conditions might be shared by approval and a quick decision? |
| [CORAK](https://github.com/f1b0-gh/corak/blob/main/docs/corak-note.md) | How can we distinguish a split vote from a vote that never happened? |
| Typed Configurational Analysis (TYCA) | After dropping unanimity from the rule, are we still counting only applications that went to a vote? |
| Dependently Typed Configurational Analysis (DTYCA) | Does the evidence settle the claim for the wider population? If it remains open, what would settle it? |

## Which applications count?

In the [grant study](../examples/panel.json), A means the vote was unanimous, B means the application arrived on time and Y means it was approved. The fifth application has no vote. A is inapplicable (`!`). A lost record of a vote that took place would be unknown (`?`). A split vote is an observed no (`0`).

[CORAK’s example](https://github.com/f1b0-gh/corak/blob/main/examples/grants.py) finds B among the four applications with votes. TYCA keeps both A and B in the declared population requirements even though the fitted rule, `-1`, tests only B. Consistency is the share of matching applications that succeeded.

| Question at a 75% cutoff | Evidence | Verdict |
|---|---|---|
| Does the deadline rule pass among applications with votes? | 2 of 2 on-time applications were approved. | Proved |
| Can we evaluate a rule requiring a vote on all five? | Unanimity has no value for application 5. | Inapplicable |
| Does the deadline alone pass across all five? | 2 of 3 on-time applications were approved. | Refuted |
| What if the fifth approval decision were missing? | Rejection gives 2/3 and approval gives 3/3. | Underdetermined |

The [Rust tests](../rust/tyca/tests/field.rs) check the change of population. To try the last row, start with the same data, declare B alone, ask about all five and hide just the fifth outcome. Run this from the repository root with `jq` and Cargo.

```sh
jq '.op = "infer" | .problem.field = ["B"] | .problem.scope = "all"
    | .rule = ["1"] | .problem.study.cases[4].outcome = "?"' examples/panel.json |
  cargo run --locked -q -p tyca | jq '.report.result.decision'
```

The two possible answers appear under `lower` and `upper`. The `stop` field identifies case 5. Recovering its approval decision settles the question in either direction.

## Why dependent types?

DTYCA draws on an idea illustrated by [Idris](https://idris2.readthedocs.io/en/latest/tutorial/introduction.html). A type can depend on a value, such as the length of a list. In DTYCA the values include the evidence and the verdict. Changing the verdict changes what a proof must establish.

Here is the [Lean definition of a claim](../lean/Warrant.lean). Each member of `W` represents one way the evidence could be completed.

```lean
structure Claim (W : Type) where
  applies : Prop
  holds : applies → W → Prop
```

The type of `holds` refers to the earlier field `applies`. To state that the claim holds in a particular completion, you must supply evidence that it applies. For the fifth application, asking whether a vote was unanimous fails at this first step. Asking whether the deadline was met makes sense.

For binary inference, [`Warranted`](../lean/Warranted.lean) depends on the rows, rule, cutoff, minimum number of matches and verdict. A compatible completion keeps the observed values and fills each eligible unknown with a yes or no. Once every compatible completion meets the minimum, each verdict requires different evidence.

| Verdict | What the proof must establish |
|---|---|
| Proved | Every compatible completion passes. |
| Refuted | Every compatible completion fails. |
| Underdetermined | One compatible completion passes and another fails. |

If no completion can supply enough matches, support is insufficient. If only some can, support is uncertain. Both are separate from a failed consistency test.

Rust validates inputs and computes reports at runtime. The optional [Lean checker](../lean/Gate.lean) checks a report against the original request. Its `inference` theorem connects an accepted binary inference to the obligations above. A proof for the four voted cases alone cannot establish the claim about all five.

[Aeneas links selected Rust functions to Lean proofs](../verification/README.md). Checking a particular report and proving a function correct for all inputs are separate guarantees. Researchers still have to justify the definitions, the choice of population and any causal interpretation.

## When does a shorter rule preserve the verdict?

On yes/no inputs, “on time with a unanimous vote, or on time with a split vote” reduces to “on time”. Under the requirement that every original condition applies, the two expressions have the same eligible population exactly when every case with a meaningful deadline also has a meaningful vote.

Eligibility and matching are different. An eligible application may be late. For two fixed, nonempty groups of matches, use the same inclusive cutoff greater than 0% and at most 100%, with enough matches in both groups. Allow every assignment of yes/no outcomes. **The two decisions agree for every assignment exactly when the groups contain the same cases.** Equal rates today give a weaker guarantee.

[Lean proves the eligibility and decision criteria](../lean/Applicability.lean) in `reuse_iff` and `cutoff_agree_iff`.

## When can one question replace two measurements?

In a separate example, five cases match a rule. Three succeeded and two outcomes are unknown. A 75% cutoff requires four successes.

Ask **“Did at least one of the two remaining cases succeed?”** Either reply settles the claim. If you can only ask about individual outcomes, a first “no” leaves both answers possible. In the worst case you need both measurements.

[Lean proves both minima](../lean/Evidence.lean) for these allowed questions. The difference matters when designing a follow-up study. A data holder who can answer a question about the group may save the researcher a second request.

## How can every pairwise table agree while the full rule changes?

The [refit example](../examples/refit.json) uses 625 records from the [2017–18 NHANES physical activity survey](https://wwwn.cdc.gov/Nchs/Data/Nhanes/Public/2017/DataFiles/PAQ_J.htm). The outcome is reported moderate recreation. The three conditions are at least 30 minutes of active travel on a typical day (A), vigorous recreation (B) and at least 30 minutes of moderate work on a typical day (C).

We deliberately chose eight outcomes to hide, one per combination of A, B and C. We kept the other 617 outcomes, all group sizes and the outcome totals for every pair of conditions. Exactly two assignments fit that evidence.

| At a 75% cutoff | First assignment | Second assignment |
|---|---|---|
| Rule fitted to the full table | B and either A or C | B alone |
| Successes among those reporting B (consistency) | 167/213 | 167/213 |
| Share of all successes captured by B (coverage) | 167/359 | 167/359 |
| Successes among those reporting only B | 5/7 | 6/7 |

The final row explains the difference. Only that group crosses the cutoff. Asking for the hidden outcome in that group settles the fit. The [Rust test](../rust/tyca/tests/refit.rs) reconstructs and fits both tables.

**Why eight?** For *k* binary conditions, assume fixed group sizes, sufficient support, a common cutoff and every outcome table that omits one condition. Knowing the exact success count in one full group then fixes all the others. Each pair total lets us recover a neighbouring count by subtraction. Fewer than 2ᵏ hidden outcomes leave at least one group fully known. This example shows how ambiguity can arise at eight when *k* is three.

Building on [Dobra and Fienberg’s work on table totals](https://sites.stat.washington.edu/adobra/Files/Papers/sju00499.pdf#page=5), the [refit model](../lean/Refit.lean) reduces the remaining possibilities to a range of values for one count. Testing a specified rule takes at most two yes/no comparisons on that count. Identifying the entire rule can require more.

## Was the conclusion justified at the time?

How much evidence had the researcher seen when they announced the result? DTYCA records events in order. A [Lean proof](../lean/Temporal.lean) shows that two investigations with the same starting study, question and sequence of events must agree up to that point, even when later records contradict one another. The [optional DyLean proof](../verification/DyLean.lean) connects this result to [DyLean’s trace model](https://github.com/BobDyLean/dylean/blob/5c4f38e89e91b2da34db61cf3875c7b08977e52f/DY/Trace/Basic.lean).

In the [history example](../examples/history.json), four cases match and the cutoff is 100%. The first three succeeded. The fourth outcome is unknown.

| Event | Verdict after the event | Was the announcement justified? |
|---|---|---|
| Announce “proved” | Underdetermined | No |
| Record a fourth success | Proved | |
| Announce “proved” again | Proved | Yes |
| Correct that observation to a failure | Refuted | |
| Withdraw the correction | Underdetermined | |

A final table alone cannot tell us which announcement was justified. The [Rust implementation](../rust/tyca/src/dtyca/research.rs) and [Lean checker](../lean/Research.lean) replay the supplied events in order. The check assumes the log accurately records what was known at each step.

Why could a proved claim become refuted? For a fixed, supported claim, [Lean proves](../lean/Evidence.lean) that a decisive verdict persists when new evidence only narrows the possibilities and leaves at least one. Correcting a success to a failure reopens a possibility that the earlier observation had excluded. Withdrawing the correction leaves the outcome unknown.

## Which evidence would change the conclusion?

In the [withdrawal example](../examples/withdrawals.json), all three applications arrived on time. Two approvals are enough. The first is already in the study. Two later records, **a** and **b**, each report another approval.

| What the researcher knows | Verdict | Which later records suffice? | Which withdrawals change the verdict? |
|---|---|---|---|
| Both a and b report approval | Proved | Either a alone or b alone | Both a and b together |
| A correction c replaces b with a rejection | Proved | a alone | a alone |
| The researcher withdraws a | Underdetermined | No later records are needed for this verdict | No withdrawal can decide it |

The correction leaves the verdict unchanged but makes **a** indispensable. Testing one withdrawal at a time would miss the joint dependency in the first row. The [`explain` event](../USAGE.md#evidence-dependencies) checks every combination at the point where it appears, keeping the initial study fixed. The table shows minimal sets. No smaller subset of the same records has the stated effect.
