# Lean Mathematics Research

**Research closeout:** [13 December 2026 closing batch](releases/2026-12-13-batch2) · exact results, scoped partial results and reproducible Lean proofs.

Lean 4 proofs and counterexamples for public research problems in graph theory, combinatorics and number theory. Each result pairs a formal statement with a readable argument and a way to replay the proof.

**Looking up a paper?** [Browse results by source, author or DOI](catalog/README.md) · [JSON catalog](catalog/proofs.json)

**Have a result?** [Contribute a proof](CONTRIBUTING.md) · [Three research starting points](contributions/README.md) · [Worked submission](examples/wowii-298) · [For research agents](AGENTS.md)

A **single useful lemma** can be enough. Submit Lean source here, or keep your project and attribution in place and contribute a proof pinned to an exact commit with a reviewable argument. Tell us what the human and AI contributors each did.

```sh
python3 tools/proof.py find Henning Yeo  # problem papers vs related citations
python3 tools/proof.py find 392f --json  # one local search, machine-readable
```

## Publication and citation

The December 13 [first batch](releases/2026-12-13-batch1) and [closing batch](releases/2026-12-13-batch2) are **public on GitHub** and contain 14 independently Lean-replayed packages. Some README files and check receipts inside those packages still say “private” or “no public push.” They describe their status when sealed and are preserved unchanged. Neither batch was registered with Palomar or peer reviewed. See each verification receipt for the exact checks that passed.

**Citation example:** CCR (WOTMCCR), research commissioning and repository maintenance; mathematical derivation and formalization by OpenAI Astra 6.3 Persistent. “Total domination and annihilation (WOW II #298).” Lean proof package, 13 December 2026. [Pinned package](https://github.com/WOTMCCR/lean-math-research/tree/67f5c9a7e6b6c7fa663a7feff643b912ed5b3611/releases/2026-12-13-batch1/WOWII298) · [Verification receipt](https://github.com/WOTMCCR/lean-math-research/blob/67f5c9a7e6b6c7fa663a7feff643b912ed5b3611/releases/2026-12-13-batch1/WOWII298/VERIFICATION.md).

For another result, cite its own package and theorem at a fixed commit, not the moving default branch. A GitHub timestamp records public disclosure, not verified priority.

## Results

Research initiated and commissioned by **CCR ([@WOTMCCR](https://github.com/WOTMCCR))**. The initial December 2026 search and Lean formalization were performed by **OpenAI Astra 6.3 Persistent** on CCR's behalf. This is an AI-generated research release, not a claim that CCR personally discovered or checked the proofs. These results have not been peer reviewed. Repository history records public disclosure, not verified priority.

| Problem | Result | Where to read |
| --- | --- | --- |
| WOW II #298 | Total domination is at most annihilation plus one; remove the one when a four-cycle exists, even with chords. | [Proof](releases/2026-12-13-batch1/WOWII298/REPORT.md) · [Checks](releases/2026-12-13-batch1/WOWII298/VERIFICATION.md) |
| Equality in the total domination bound | Structural classification for all nontrivial connected simple graphs, including cacti and exceptional theta graphs. | [Proof](releases/2026-12-13-batch1/SharpAll/REPORT.md) · [Checks](releases/2026-12-13-batch1/SharpAll/VERIFICATION.md) |
| Linear hypergraphs | Regular, resolvable counterexamples to (k+1)τ ≤ n+m for every k ≥ 33. Not an exact minimum. | [Proof](releases/2026-12-13-batch1/LinearThreshold/REPORT.md) · [Checks](releases/2026-12-13-batch1/LinearThreshold/VERIFICATION.md) |
| Euler brick Conjecture E | No edge is a prime power or twice a prime power. Does not require an integer body diagonal. | [Proof and replay](snapshot/sources/EulerBrick-Conjecture-E-Lean436) |
| WOW II #392f | 31-vertex counterexample to the original statement, with unbounded violations. Minimum degree 1. | [Edge list and short proof](snapshot/sources/WOWII-392f-31-Lean433) |
| WOW II #402 | The original inequality already had a published counterexample. Here the exact worst violation on connected n-vertex graphs is floor((n−12)/2) for n ≥ 29. | [Extremal results](snapshot/sources/WOWII-402-Global-Lean433) |
| Eisenstein family #13 | Infinite order of the specified family point, with consequences for two-face Eisenstein brick families. | [Proof and replay](snapshot/sources/Eisenstein-Order-Lean433) |
| Polynomial cuboids #15 | Geometric root restriction in characteristic other than 2 and sharp distinction from base-field roots. | [Proof and replay](snapshot/sources/TwoRoot-Fresh-Lean433) |
| Integer perfect cuboids | Stronger necessary conditions only. Existence remains unresolved. | [Proof and replay](snapshot/sources/Cuboid-ThreeFifths-14396-Lean433) |
| WOW II #418b / #434d / #434e | Independent Lean proofs and extensions of claims with prior public written arguments. | [Proof and replay](snapshot/sources/WOWII-434de-418b-Lean4331) |

- [13 December 2026 release](releases/2026-12-13-batch1): three independently replayed results. Direct kernel checks are not a successful protected Palomar preflight.
- [公布版复核说明 / Verification addendum](release-verification/README.md) · [第三方归属与许可 / Third-party notices](THIRD-PARTY-NOTICES.md)
- [中文导读](snapshot/REPORT.md) · [Reproduction index](snapshot/INDEX.md) · [Contribution and prior-work assessment](ASSESSMENT.md)
- The archived snapshot keeps third-party notices and permission terms where present. Third-party material retains its original licensing. Public disclosure is not a license statement for the whole collection.
- For a first independent check, start with the #392f edge list and paper proof. For a full Lean replay, follow the pinned toolchain and commands in the corresponding proof folder. The snapshot integrity verifier is separate from proof checking.
