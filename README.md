# Lean Mathematics Research

**New:** [13 December 2026 research batch](releases/2026-12-13-batch1) · three independently replayed Lean results.

Machine-checked results for publicly posed mathematical problems, with exact statements, readable arguments, pinned Lean source and replay instructions.

Research initiated and commissioned by **CCR ([@WOTMCCR](https://github.com/WOTMCCR))**. The December 2026 search and Lean formalization were performed by **OpenAI Astra 6.3 Persistent** on CCR's behalf. This is an AI-generated research release, not a claim that CCR personally discovered or checked the proofs. These results have not been peer reviewed. Repository history records public disclosure, not verified priority.

| Problem | Result | Where to read |
| --- | --- | --- |
| Euler brick Conjecture E | No edge is a prime power or twice a prime power. Does not require an integer body diagonal. | [Proof and replay](snapshot/sources/EulerBrick-Conjecture-E-Lean436) |
| WOW II #392f | 31-vertex counterexample to the original statement, with unbounded violations. Minimum degree 1. | [Edge list and short proof](snapshot/sources/WOWII-392f-31-Lean433) |
| WOW II #402 | The original inequality already had a published counterexample. Here the exact worst violation on connected n-vertex graphs is floor((n−12)/2) for n ≥ 29. | [Extremal results](snapshot/sources/WOWII-402-Global-Lean433) |
| Eisenstein family #13 | Infinite order of the specified family point, with consequences for two-face Eisenstein brick families. | [Proof and replay](snapshot/sources/Eisenstein-Order-Lean433) |
| Polynomial cuboids #15 | Geometric root restriction in characteristic other than 2 and sharp distinction from base-field roots. | [Proof and replay](snapshot/sources/TwoRoot-Fresh-Lean433) |
| Integer perfect cuboids | Stronger necessary conditions only. Existence remains unresolved. | [Proof and replay](snapshot/sources/Cuboid-ThreeFifths-14396-Lean433) |
| WOW II #418b / #434d / #434e | Independent Lean proofs and extensions of claims with prior public written arguments. | [Proof and replay](snapshot/sources/WOWII-434de-418b-Lean4331) |

- [公布版复核说明 / Verification addendum](release-verification/README.md) · [第三方归属与许可 / Third-party notices](THIRD-PARTY-NOTICES.md)
- [中文导读](snapshot/REPORT.md) · [Reproduction index](snapshot/INDEX.md) · [Contribution and prior-work assessment](ASSESSMENT.md)
- The archived snapshot keeps third-party notices and permission terms where present. Third-party material retains its original licensing. Public disclosure is not a license statement for the whole collection.
- For a first independent check, start with the #392f edge list and paper proof. For a full Lean replay, follow the pinned toolchain and commands in the corresponding proof folder. The snapshot integrity verifier is separate from proof checking.
