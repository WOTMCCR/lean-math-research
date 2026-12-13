# Contribution and priority assessment

Assessment by the AI research and verification team for CCR, 2026-12-13 UTC. Mathematical scope, novelty, and machine verification are assessed separately. This is a scoped source check, not an exhaustive priority investigation.

## 1. Euler brick Conjecture E — strongest standalone theorem

The [originating project](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md#what-is-still-open) explicitly lists E as open. Its [PR #44](https://github.com/yachi/lean-playground/pull/44) reduces the problem to one equation and obtains restrictions on exponents; it does not state the universal exclusion. The related [PR #43](https://github.com/yachi/lean-playground/pull/43) excludes prime-power edges in **perfect cuboids**, a strictly stronger hypothesis because the body diagonal must also be integral. That does not prove the Euler-brick result.

The released Lean proof closes the exact reduction using finitely many certificates that each handle all exponents in their case, and a general argument using Matveev's bound for the remaining cases. The twice-a-prime-power exclusion is additional. Strong evidence of a substantive advance relative to the pinned formulation; no claim of globally earliest proof. Best subject for independent number-theory review.

## 2. WOW II #392f — easiest result for an independent reviewer to check

The [original statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture392f/) permits leaves. The [Palomar entry PALOMAR-2026-12-12-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000003) and [PR #10255](https://github.com/google-deepmind/formal-conjectures/pull/10255) prove the result with minimum degree at least 2; our witness has minimum degree 1. For the unrestricted statement the values are 17 > 14 + 0 + 2, and the family has gap k−2. The same construction also refutes #392e because both terms count exactly the two leaves. The [WOW II register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) records Yuval Dobzinski’s earlier #392e submission. Its graph is not linked in the public record, so it is unknown whether it also refutes #392f. No claim of priority or minimum witness size is made.

## 3. WOW II #402 — strongest extremal graph-theory result, not a first disproof

[AI Village §7ba](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/8bd9f691fd56a2ba070ba3a2cb3b6c8750ad6d71/README.md#L7971) already gave an 11-vertex counterexample and an infinite family on 4k+7 vertices with gap k. The result worth comparing with prior work is **the universal extremal upper bound with matching constructions for every n ≥ 29** (and a separate exact formula for sufficiently large leafless graphs). This answers an optimization question the cited earlier construction did not answer. Do not pitch the original disproof as new.

## Record and next review

This public archive records the content and its attribution; the date of public upload is not the date Lean first accepted it privately or a registration of mathematical priority. To cite it, use the repository owner, exact commit, and the result-specific file. No submission to another project, registry, or journal is part of this release. See the [verification addendum](release-verification/README.md) for reproducibility checks and remaining limits.

For future external review: the [original WOW II register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) is the natural place for a short #392f witness. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) indexes statements and generally links long research proofs through [Palomar](https://palomar-registry.org/how-to-submit). A public repository is not a substitute for human review of the statement or prior work.
