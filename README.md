# TYCA and DTYCA

**Can you simplify a rule without changing who it applies to?** And if some facts are missing, how much more do you need to know before you can trust the result?

**Typed Configurational Analysis (TYCA)** keeps track of which cases count as you simplify a rule. **DTYCA** tells you what the evidence supports, what remains uncertain and what to ask next.

[Try it](#try-it) · [Usage guide](USAGE.md) · [What Lean proves](verification/README.md)

## Why this matters

Imagine [five grant applications](examples/panel.json). Four went to a vote. Among those four, both applications that met the deadline were approved. The two that missed it were rejected.

You started by asking whether the vote was unanimous and whether the deadline was met. The pattern is the same for both kinds of vote, so you simplify the rule to **“met the deadline.”**

The fifth application also met the deadline, but it was rejected without a vote. Was the vote unanimous? That question has no answer. A lost voting record could turn up later. A vote that never happened has no result to find.

Suppose a rule passes if at least 75% of the cases it matches succeed. This percentage is called **consistency**.

| Which applications do you count? | Successes among those that met the deadline | Result |
|---|---:|---|
| Only those that went to a vote | 2 of 2 (100%) | Pass |
| All five applications | 2 of 3 (67%) | Fail |

The rule reads the same in both rows. The group changed. TYCA keeps the original group with the rule. You can [test the wider claim separately](rust/tyca/tests/field.rs).

## What this adds to QCA

[Qualitative Comparative Analysis (QCA)](https://www.bookdown.org/dusadrian/QCAbook/truthTable.html) studies which combinations of conditions go with an outcome. Researchers already have tools to [compare groups](https://journal.r-project.org/articles/RJ-2018-031/) and [reason about missing outcomes](https://ideas.repec.org/p/fri/fribow/fribow00450.html).

The grant example shows how the research question changes.

| Method | What it adds | Example |
|---|---|---|
| [Combinational Regularity Analysis (CORA)](https://doi.org/10.1177/08944393241275640) | Looks for patterns shared by several outcomes | If we also recorded response times, could the same conditions help explain both approval and a quick decision? |
| [CORAK](https://github.com/f1b0-gh/corak) | Distinguishes “no” from “the question does not apply” | How can we record that there was no vote without calling it a divided vote? |
| TYCA | Checks what stays the same when a rule changes | If we drop unanimity from the rule, are we still counting only applications that went to a vote? |
| DTYCA | Checks what follows from incomplete evidence | If the fifth decision were missing, could we still say the deadline rule passes for all applications? |

**Why go beyond CORAK?** Run [the same five applications in CORAK](https://github.com/f1b0-gh/corak/blob/main/examples/grants.py). It finds the deadline rule and reports 100% consistency among the applications with votes. That answer is correct for those cases. The short rule alone leaves a question open. Should a researcher who reuses it count the fifth application?

TYCA makes the choice explicit. DTYCA shows what evidence would settle the wider claim. If the fifth decision were missing, approval would give 3 out of 3 and rejection would give 2 out of 3. At 75%, that one decision changes the answer.

## Three scientific results

### 1. When can you safely reuse a rule?

First check who is eligible. If a case must meet the requirements of every condition in the original rule, a shorter rule can hide one of those requirements. That is what happened to the requirement for a vote.

Then check who matches. Two rules give the same pass or fail decision for every possible pattern of outcomes **exactly when they match the same cases**. This assumes both rules match at least one case and use the same cutoff above 0% and at most 100%. [See the proof](lean/Applicability.lean).

### 2. One good question can save a measurement

Five cases match a rule. Three succeeded. Two outcomes are unknown. At a 75% cutoff you need four successes.

Ask **“Did either of the two remaining cases succeed?”** One yes or no settles it. If you have to ask about each case separately, a first “no” leaves the answer open. You may need both replies. [Lean proves these are the minimum numbers of questions](lean/Evidence.lean) for this example.

### 3. Every smaller table can agree while the full answer changes

We constructed an [example](examples/refit.json) from 625 records in the [NHANES physical activity survey](https://wwwn.cdc.gov/Nchs/Data/Nhanes/Public/2017/DataFiles/PAQ_J.htm). We asked who reported moderate recreation. The three conditions were vigorous recreation, at least 30 minutes of active travel and at least 30 minutes of moderate work on a typical day.

We hid eight answers but kept the outcome totals for every pair of conditions. Exactly two ways of filling in the answers fit all those totals.

| At a 75% cutoff | First possibility | Second possibility |
|---|---|---|
| Rule | Vigorous recreation **and** either active travel or moderate work | Vigorous recreation alone |
| Consistency of vigorous recreation alone | 167 of 213 | 167 of 213 |
| Coverage of vigorous recreation alone | 167 of 359 | 167 of 359 |

**Coverage** measures how many of the people who reported moderate recreation the rule captures. Even knowing both scores leaves [two possible rules](rust/tyca/tests/refit.rs). One question settles it. Among the eight people, did the one who met only the vigorous recreation condition also report moderate recreation?

**Why eight?** Three yes/no conditions give eight possible combinations. If even one combination has a fully known success count, the pairwise totals let us work out the others. Eight hidden outcomes, one in each combination, can leave two answers.

For *k* yes/no conditions, **fewer than 2ᵏ hidden outcomes guarantee agreement on which groups pass**. This assumes we know the size of every group, have enough cases in each, use one cutoff and have all the outcome tables that leave out one condition.

Building on [Dobra and Fienberg’s work on table totals](https://sites.stat.washington.edu/adobra/Files/Papers/sju00499.pdf#page=5), the [model](lean/Refit.lean) shows how to test a proposed rule with at most two yes/no questions about one group's success count.

## Why use formal models?

A test can show what happened to the five applications. A proof can tell us when the same reasoning works for any number of applications. This lets us separate two questions.

**Was the calculation correct?** Rust runs the analysis. The optional Lean verifier checks the answer against the original request. For example, it can check that a search found every passing combination that would fail if you dropped any part of it.

**Does the evidence justify the conclusion?** DTYCA checks whether the rule applies and whether enough cases match. If so, it can show that the rule always passes, always fails, or could go either way. In the last case, it gives an example for each answer.

These guarantees depend on the data and assumptions you supply. They cannot establish that the sample represents a wider population or that a condition caused the outcome.

## Try it

With Rust and Cargo installed, run these commands from the project folder.

```sh
cargo run --locked -q -p tyca -- examples/infer.json
cargo run --locked -q -p tyca -- examples/design.json
cargo run --locked -q -p tyca -- examples/refit.json
```

For a checked answer, install Lean with elan and use the verifier. You can also check a saved answer against your original input.

```sh
elan toolchain install "$(cat lean-toolchain)"
scripts/tyca-verified examples/infer.json > answer.json
scripts/tyca-verified --check examples/infer.json answer.json
```

The verifier prints the checked record only on success. A rejected record or exhausted verifier gives no scientific verdict. See the [usage guide](USAGE.md), [proof inventory](verification/README.md) and [compact binary format](spec/wire-v1.md).

## License

TYCA and DTYCA are licensed under the [Apache License, Version 2.0](LICENSE).
