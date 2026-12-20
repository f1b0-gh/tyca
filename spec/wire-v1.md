# Compact binary inference, version 1

Use this input for **one fixed rule on one population**. Each case records what is known about matching the rule and about the outcome. The result decides whether consistency reaches an inclusive rational cutoff across all compatible completions. No search budget, floating point or supplied endpoint counts enter this operation.

## Input and output

Select version 1 with `tyca --binary [FILE|-]`, `tyca::decide_bytes(&[u8])` or `tyca.decide_bytes(data)` in Python. The input is a single sequence of unsigned bytes. End of input closes the request. There is no embedded version tag, length, padding or newline.

The first three bytes are numerator p, denominator q and minimum number of matches k, in that order. Require 0 ≤ p ≤ q, q ≥ 1 and k ≥ 1. Each value fits in one byte. All remaining bytes describe cases in order. Positions identify cases. Repeated rows represent distinct cases.

| Possible matches for this rule | Y = 0 | Y = 1 | Y unknown |
|---|---:|---:|---:|
| Never | 0 | 1 | 2 |
| Always | 3 | 4 | 5 |
| Either | 6 | 7 | 8 |

Byte 9 marks a case outside the domain of the question. One such case blocks a claim about the full population. To restrict the population, select and document the eligible cases first. Treat unknown matches and outcomes as independent within and across cases. Shared restrictions such as published marginal counts require a different model.

The result is one byte. Apply the following tests in order.

| Byte | Meaning |
|---:|---|
| 255 | Fewer than three header bytes, invalid policy or any case byte above 9, even after a 9 |
| 0 | Inapplicable to this population |
| 1 | All compatible datasets have fewer than k matches, including an empty population |
| 2 | Some datasets meet k and others fall short |
| 3 | All datasets meet k and pass |
| 4 | All datasets meet k and fail |
| 5 | All datasets meet k, with both a passing and a failing dataset |

A dataset with h successful matches out of s matches passes when h × q ≥ s × p. The CLI writes one raw byte, including for a malformed request. The CLI rejects input exceeding 16 MiB and reports file and stream errors separately. The Rust function takes any byte slice. The Python binding returns a Python integer.

## Example

With five certain matches, three known successes and two unknown outcomes, 3/5, 4/5 and 5/5 are all attainable. At 3/4 the result is 5. The first three cases alone would pass under every completion.

```sh
printf '\003\004\001\004\004\004\005\005' |
  cargo run --locked -q -p tyca -- --binary | od -An -tu1
```

After installing the Python binding, `tyca.decide_bytes(bytes([3, 4, 1, 4, 4, 4, 5, 5]))` gives the same answer.

## What connects the bytes to a field

[The Lean specification](../lean/Wire.lean) quantifies over complete datasets. [The Aeneas proof](../lean/Refinement/Bytes.lean) covers the translated Rust function on every input slice, including errors. [The counting proof](../lean/Refinement/Scan.lean) and [decision proof](../lean/Refinement/Stream.lean) establish the intermediate steps.

For a named `infer` record, `support.cells` contains the case bytes in eligible ID order. The shared `evidence` function accepts u32 policy fractions and u64 minimum support. Packing a larger policy into this header by truncation changes the question. Keep the named interface for those policies.

[The projection check](../lean/Projection.lean) compares the outcome and the possibilities of a failed match, a nonmatch and a successful match at each position. It evaluates a whole disjunction under each common assignment, so a condition occurring in several terms keeps the same value. When this check passes on eligible rows, `projection_exact` proves equality of the sets of attainable (h, s) pairs. `evidence_for_rule` transfers the Rust verdict to the original rule. This transfer preserves the claim for this rule. The bytes do not identify which missing condition to measure, support a different rule, or preserve joint constraints between cases. For saved JSON, [the named check](../lean/Bindings.lean) resolves the field and the supplied byte array in the original document. [The conclusion theorem](../lean/Warranted.lean) gives the meaning of its decision on compatible completions.
