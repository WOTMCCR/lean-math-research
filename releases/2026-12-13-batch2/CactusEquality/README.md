# Sharp cacti and block graphs

**Private standalone Lean 4 project.** No public push, registry submission or public priority claim. This project answers Bujtás and Jakovac's [Problems 5.1 and 5.2](https://amc-journal.eu/index.php/amc/article/download/1378/1284#page=19) on p. 201 of *Ars Mathematica Contemporanea* 16 (2019). The results concern finite undirected simple connected graphs of order at least two.

* **Cacti.** Total domination exceeds annihilation by one exactly for the recursive forms below. Turn a cycle of length 2 modulo 4 with one externally attached position into a pendant edge at that position. The allowed stopping states are a cycle of length not divisible by four, or a tree with a set of marks containing every leaf, no marked vertex above degree two, and exactly one marked neighbour at every vertex. This is a local test, not a comparison of the original two quantities.
* **Block graphs.** The answer to the stated existence question is no. More strongly, in any connected graph on more than three vertices a triangle forces total domination to be at most annihilation.
* **One example, two versions.** Two hexagons with one common vertex have both parameters equal to six. This qualifies the example in the earlier author manuscript and Jakovac 2026 v2. It does not contradict the different example printed in 2019, which joins disjoint hexagons by a path of length three.

## What to read

1. [English report](REPORT.md), [self-contained companion argument for the cutoff](BOUND.md), [prior work and source status](SOURCES.md).
2. [Readable challenge](Challenge.lean), [proved endpoints](Solution.lean), [complete axiom inspection](Axioms.lean).
3. [Verification boundaries, hashes and logs](VERIFICATION.md). The static checks and separate direct kernels passed. The full sandboxed workflow did **not** pass on this host, and no official preflight was attempted.
4. [Draft registry metadata](formalization.yaml), [comparator configuration](comparator.json), [Apache-2.0 licence](LICENSE).

## Verified statements

| Theorem in CactusExtremality | Scope |
|---|---|
| cactus | Every connected nontrivial cactus; both implications with purely local certificates |
| block_graph | Every connected graph of order >3 having a cycle and the cycle-clique property |
| triangle | Every connected graph of order >3 with three pairwise adjacent vertices |
| criterion | Sharpness iff size plus number of leaves is less than twice total domination, for order >2 |
| identified_hexagons | Connected explicit graph on Fin 11; size 12, both parameters 6 |

Challenge intentionally contains five theorem placeholders only. Solution imports neither it nor any placeholder. The list of definition holes is empty: the configured theorem statements depend on the actual predicate bodies and those bodies must agree. Changing only the selected-degree condition to three in a temporary challenge was correctly rejected by Comparator. The ordinary simple cycle predicate uses an injective cyclic listing; edge equality ignores the listing orientation. A finite subtree is tested by the cut characterization of connectedness and absence of simple cycles, not by assuming a labelled family is complete.

## Reproduce

Use the exact Lean toolchain in lean-toolchain (Linux x86-64 used here), the checked-in Lake manifest, and Python 3.11 or newer. In a new private copy with read access to the pinned open-source dependencies:

~~~sh
lake exe cache get
lake --no-cache build Challenge Solution Axioms
lake env lean -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
~~~

For a new output tree and independent proof-object checks, with the pinned Lean binaries on PATH and compiled dependency paths supplied by Lake:

~~~sh
lake env python3 scripts/replay.py --out /tmp/cactus-fresh --fresh
lake env python3 scripts/comparator_core.py /tmp/cactus-fresh
lake env python3 scripts/controls.py /tmp/cactus-fresh
~~~

The replay script rejects an already existing output directory. It rebuilds all project sources one at a time with warnings fatal except in Challenge, prints and checks the axiom sets, optionally performs a complete kernel replay, generates both NDJSON exports and runs the Lean default kernel, con-ron and NanoDa directly. The additional core script loads the **pinned official Linux shared Lake library**, reads the two exports, and reports the two static Comparator checks without importing the proof modules. The controls script creates isolated negative tests and leaves the original files unchanged. The direct checks are not a replacement for isolation.

For the separate standard protected workflows on a suitable Linux host:

~~~sh
lake comparator --config comparator.json
lake env python3 scripts/replay.py --out /tmp/cactus-protected --fresh --comparator
~~~

The latter uses the pinned checker paths in a temporary local configuration, following the Palomar template. The stable submitted configuration does not set external_kernels. No script in this project pushes, submits, sends email or contacts any author. The official reusable preflight is a separate requirement before any future authorized registration.

To check source identity, supply the three files listed in [SOURCES.md](SOURCES.md) to the alignment script. To check the draft metadata, supply the directory containing v0.4.schema.json, arxiv-codes.json and msc.json as used by the Palomar template, with Python packages PyYAML and jsonschema available. To rerun the finite diagnostic, use Python's standard library:

~~~sh
python3 scripts/align.py /path/to/source-files
python3 scripts/metadata.py /path/to/reference-data
python3 verification/finite-structure-audit.py
~~~

## Lean proof map

* TotalDomain: pinned graph invariant definitions. CoverBasics through Cutoff: the companion argument, including mixed transversals, weighted domination, two-set extensions and the minimum-degree-sum cutoff. Sharp: criterion, triangle and block obstructions.
* CactusDefs, Local and RingTools: simple cyclic lists, local strictness and connected induced graphs. CactusEdges and CactusBridge: the ordinary edge-disjoint cycles hypothesis implies the separation property.
* Branches, RootGrowth and Gluing: rooted construction with one permanent exemption and at most one temporary promise. BinaryPatterns and RingPatterns: cycle membership lists, including the same-parity case.
* Pruning, CycleBudget, StepCounts, Compression, Expansion: exact changes in edge/leaf budget and in cover cost. Spines and TreeEnd: the acyclic edge count. ForestDual and TreeCode: a direct open-packing argument and the local saturation certificate.
* Classification and CactusForms: induction assembling both directions, including the two-vertex case. Hexagons: exact finite example by adjacency and covering inequalities.

## Attribution

CCR (WOTMCCR) commissioned autonomous research and set the verification and publication boundaries. OpenAI GPT-6.3 Astra generated the derivations, formal proofs, experiments and report; separate automated reviews examined source semantics, proof and finite tests. No human proof contribution, peer review, historic priority or registration is asserted. See the draft metadata and references for the distinction between historical mathematics, the current results and their formalization.
