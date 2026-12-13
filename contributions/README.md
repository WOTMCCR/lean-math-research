# Research starting points

[How to contribute](../CONTRIBUTING.md) · [Completed example](../examples/wowii-298) · [Existing pull requests](https://github.com/WOTMCCR/lean-math-research/pulls)

Here are three ways to build on a specific result. They identify gaps **relative to this collection**, not claims that nobody has solved them. Look for newer work first. An unrelated research problem with a public statement is welcome too.

### A smaller witness for WOW II #392f

[Start with the 31 vertices](../snapshot/sources/WOWII-392f-31-Lean433/README.md) and [the actual Lean statement](../snapshot/sources/WOWII-392f-31-Lean433/Graph392.lean). Can you give a smaller graph with a checked strict violation? Or rule out smaller orders over a meaningful range with a certified search?

Keep the minimum-degree set distinct from the degree-two set. The known witness has leaves. Supply the adjacency data and proofs of the relevant bounds; a solver transcript is not a certificate. A smaller witness alone does not imply minimality.

### A verified recognizer for sharp graphs

[Section 7](../releases/2026-12-13-batch1/SharpAll/REPORT.md#7-recognition-without-computing-g-or-a) describes a recognition procedure. [The classification](../releases/2026-12-13-batch1/SharpAll/Solution.lean) is in Lean, but the illustrative C++ implementation is not a verified extraction. A useful first step is a computable checker for the terminal tree certificate with a proof of soundness and completeness. The full target is a decision procedure equivalent to `γₜ(G) = a(G) + 1`. Separate correctness from any time bound.

### A better bound for linear hypergraphs

[The proof for every k ≥ 33](../releases/2026-12-13-batch1/LinearThreshold/REPORT.md) establishes an upper bound on the first failing uniformity. It does not give the minimum. A linear 32-uniform example with `33τ > n + m` would improve this particular bound. See [the finite criterion](../releases/2026-12-13-batch1/LinearThreshold/Challenge.lean) and [prior work](../releases/2026-12-13-batch1/LinearThreshold/SOURCES.md).

Certify uniformity and pairwise intersections of size at most one. Prove a lower bound for **every** transversal, not just a large example of one.

---

New records live in their own subdirectories here. Use `python3 tools/proof.py find --json` from the repository root for the combined index; no shared file needs editing for a submission.
