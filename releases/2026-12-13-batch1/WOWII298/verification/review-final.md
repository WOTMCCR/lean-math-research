# Independent Lean and semantic audit: WOW II #298

Primary audited snapshot: 0f4af490654ccdb6f78274dbc2ecfda37b74d4d3,
project work/2026-12-13/projects/WOWII298. Compiler 4.35.0-rc2,
commit 11acb17ec6b07a8f9e9173e6845197929540936b.
Secondary check: the only changed Lean file at 21ec96a41ecd2cacf792d39d49f05d2133cb9499,
CoverPairs.lean.

## Reproducibility and trusted closure

Extracted the exact Git tree with git archive into an independent source
directory. SHA-256 of each exact file is recorded. Compiled all 14 Lean
modules independently into an empty output directory, using the package's
autoImplicit=false and relaxedAutoImplicit=false. No project .olean was
borrowed. The original source's one extra warning is an unused Y simp
argument in CoverPairs. Challenge has four intentional statement holes;
it is independently compiled and not imported by the proof.

Mathlib Git commit 065356127b1dc0016f66b7283ce0ce2c4055aa55 and
all eight transitive package checkouts matched the lockfile and had clean
git status. Reused matching dependency objects rather than claiming a
from-source Mathlib rebuild. The addon path contains 1,096 Mathlib
objects: 1,074 overlap with the base cache and have identical SHA-256;
22 are new relative to the base (list recorded separately). Their origin
is the pinned Mathlib source checkout, not a project proof. The fresh
closure replay checks elaborated terms, not independent provenance of
every Mathlib binary from source.

The clean project build's 16 #print axioms audits all equal
[propext, Classical.choice, Quot.sound], including each of the four
exports. A 14-file trust-token scan found no sorry, admit, custom axiom,
native_decide, implemented_by, unsafe, ofReduceBool or skipKernelTC
on the solution path; the only hits were the four intentional Challenge
holes. Source semantics and trust logs accompany the build.

**Full imported closure PASS:** `leanchecker --fresh Solution` exited 0.
Started at 07:55:43 UTC and completed 08:06:18 UTC (635 s). This replays
all imported and project declarations into a fresh Lean kernel environment;
it is not a separate kernel implementation. A separate kernel replay of
all 12 project proof modules into their surrounding imported environments
(checked without --fresh) also exited 0 (08:03:36–08:05:47 UTC). Both final
logs and the proof source receipts are hashed in SHA256SUMS.

Corrected CoverPairs at 21ec96a differs in Lean code only by changing
simp [Y,P] to simp [P], plus the snapshot adds helper scripts and
evidence. I independently compiled that exact changed file with
warningAsError=true, exit 0. Its public .olean is byte-identical to
the original public .olean (SHA-256 30c0c6d34af775b3483d3692e95967eac0a84d58ea4b6a317d2cd3fadc5da43f).
Private/server files differ, so this check is not a whole-snapshot
fresh replay at 21ec96a.

## Fidelity to the original conjecture

Compared directly fetched pinned upstream source text at Formal
Conjectures commit 8d74a57aadafa82413b97f04af34c2b363427eef (five
definitions and original theorem header) against both Challenge and
proof-domain copies using a private normalized script. Checked no change
to namespace, typeclasses, quantifiers, hypotheses, vertex-distinctness
conditions, graph data or conclusion. The declaration takes a connected
finite simple graph on more than two vertices and branches on any
four distinct vertices joined cyclically; extra edges are allowed.
IsTotalDominating covers *every* vertex by an open neighbourhood
including members of its set. AnnihilationNumber optimizes eligible
degree submultisets, retaining multiplicities; for each size, the
ascending prefix of that size is the minimum possible sum, so this
equals the catalogue definition. Challenge and Solution give four
identical target statements according to comparator.json. The
additional plus-one theorem includes K2, but does not change the main
claim’s original order bound.

Primary references: [UHD catalogue, #298 at pp. 174–175](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=174)
and [pinned public Lean statement](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean).
Independent source excerpt receipts and local hashes are preserved.

## Prior work and release boundary

[Jakovac, arXiv:2609.10795v2](https://arxiv.org/html/2609.10795v2)
proves +1 at minimum degree two, obtains no +1 at its high cutoff, and
identifies pendant-vertex graphs as the residual case for the ordinary
total domination–annihilation conjecture. That is not the full target.
[Prior Bujtás–Jakovac cactus/block paper](https://omr.fnm.um.si/wp-content/uploads/2018/03/TD-Annihilation-Cactus-Block-6.pdf)
and the catalogue identify prior graph classes, including trees and
quasi-trees; these are not new case-specific claims. The public
Formal Conjectures page still showed an open placeholder in the checked
snapshot. Public search and direct Palomar revision 2620 queries found
no matching exact result for three named search probes; this is not a
guarantee of originality or priority. Bibliographic priority of the
new auxiliary formulas was not certified in this build audit.

Exact 0f4af49 is a mathematical source snapshot, not yet a verified
Palomar submission. It lacks formalization.yaml, an expected independent
review/provenance metadata file under the current official policy, and
the broader private repository lacks a conventional root LICENSE if
that whole repository were elected as submission source (the selected
project directory itself has LICENSE). A dedicated export repo with
project at root addresses the latter convention. I did not execute
full official sandboxed Comparator, external kernels, publish or send
anything; do not conflate a local Lean check with those actions.

