# WOW II #298 · example only

This [sample record](proof.json) points to an **already released** proof. Do not submit it again.

## Statement and scope

For a finite connected simple graph of order greater than two, its total domination number is at most the annihilation number plus one. Drop the one if there is a four-cycle, **even with chords**. [The source](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean) and [the proof](../../releases/2026-12-13-batch1/WOWII298/Solution.lean) both require four distinct vertices and the four edges, not absent diagonals. The result is an inequality, not the classification of equality.

## Proof and prior work

A weighted cover of open neighbourhoods handles leaf constraints. A second construction grows two sets from a cycle, leaving at most one obligation to a future vertex. A degree-sum cutoff combines the estimates. [Jakovac, 2026](https://arxiv.org/abs/2609.10795v2) treats minimum degree at least two for the general plus-one bound; this argument admits leaves. See [the argument and other precedents](../../releases/2026-12-13-batch1/WOWII298/REPORT.md). No priority claim.

## Replay and evidence

At repository commit `50e05d82ce97576d195b1f0356ad7d41c36d90d1`, Lean `4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`, with all locked dependencies available:

```sh
cd releases/2026-12-13-batch1/WOWII298
lake build Solution Axioms
lake env lean Axioms.lean
lake env leanchecker -v --fresh Solution
```

[Recorded run](../../releases/2026-12-13-batch1/WOWII298/verification/298-replay-full.log) for `#print axioms WrittenOnTheWallII.GraphConjecture298.conjecture298`:

```text
'WrittenOnTheWallII.GraphConjecture298.conjecture298' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [verification record](../../releases/2026-12-13-batch1/WOWII298/VERIFICATION.md) distinguishes fresh kernel replay from protected Comparator runs. The latter were blocked, not successful. This example is not a Palomar registration.
