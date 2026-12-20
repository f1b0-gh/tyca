# TYCA and DTYCA

**When a condition disappears from a rule, can you apply the rule to more cases?**

[Qualitative Comparative Analysis (QCA)](https://www.bookdown.org/dusadrian/QCAbook/truthTable.html) studies which combinations of conditions go with an outcome. This project asks when you can [reuse a finding](docs/science.md#what-this-adds-to-qca).

- **Typed Configurational Analysis (TYCA)** records which cases each condition applies to. A simplified rule keeps its original population.
- **Dependently Typed Configurational Analysis (DTYCA)** checks what the evidence supports. Inspired by Idris, it uses [dependent types in Lean](docs/science.md#why-dependent-types) to make the data, rule and verdict part of the proof’s type. A proof for one population cannot automatically carry over to another.

## Why formal modelling matters

Four of [five grant applications](examples/panel.json) went to a vote. Among those four, both on-time applications won approval, one unanimously and one by a split vote. Both late applications failed. The rule simplifies to **“on time”**.

The fifth application arrived on time and was rejected without a vote. At a 75% approval cutoff, the rule **passes among applications with votes (2/2)** and **fails across all five (2/3)**.

Now hide the fifth decision. Approval gives 3/3 and rejection gives 2/3. [Recovering that decision](docs/science.md#which-applications-count) would settle the wider claim. DTYCA can also show [when a conclusion became justified](docs/science.md#was-the-conclusion-justified-at-the-time) and [which records it depends on](docs/science.md#which-evidence-would-change-the-conclusion).

Rust computes the answer. Lean can check both the calculation and the inference. Proving that the rule passes requires it to pass in **every** dataset compatible with the evidence. Here **two** compatible datasets give opposite answers, proving that the evidence leaves the question open.

## Three scientific results

- With enough matches and a common positive cutoff, [two rules agree for every outcome pattern exactly when they match the same cases](docs/science.md#when-does-a-shorter-rule-preserve-the-verdict).
- [One question about a group can replace two individual measurements.](docs/science.md#when-can-one-question-replace-two-measurements)
- [Every pairwise table can agree while the full analysis gives different rules.](docs/science.md#how-can-every-pairwise-table-agree-while-the-full-rule-changes)

## Try it

Run the grant example with Rust and Cargo.

```sh
cargo run --locked -q -p tyca -- examples/panel.json
```

[Usage guide](USAGE.md) · [What Lean proves](verification/README.md) · [Apache 2.0](LICENSE)
