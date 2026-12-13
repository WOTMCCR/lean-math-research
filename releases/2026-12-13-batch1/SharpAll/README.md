# The equality cases for total domination and annihilation

Private Lean 4 research package · **not submitted or registered**.

Start with the [mathematical report](REPORT.md), [cactus appendix](CACTUS.md), [inequality appendix](BOUND.md), [prior-work ledger](SOURCES.md), [verification receipt](VERIFICATION.md) and [executable checks](CHECKS.md). The report separates what is proved from what was searched or experimentally tested. The earlier cactus-only result and the inequality proof are prerequisites to this stronger theorem, not independent counts of new discoveries.

## Endpoints

All five named declarations live in namespace TotalExtremality in [Solution.lean](Solution.lean).

| Declaration | Meaning |
|---|---|
| classification | The complete if-and-only-if for connected graphs of order ≥2. |
| outside_cacti | The only sharp graph outside the cacti is a pure three-arm theta with every length 1 mod 4. |
| quasi_trees | A nonrecursive classification for the question after Theorem 1.2 of Hua et al. |
| theta_values | Exact order, size and the two numerical invariants on the exceptional family. |
| subgraph_obstruction | Cactus in the unoriented edge-disjoint sense iff no theta subgraph exists. |

Challenge and Solution are separate worlds. Challenge repeats the definitions and uses five intentional theorem placeholders, and imports only Mathlib modules. Solution does not import Challenge. The declaration vector in comparator.json contains the five names and no definition holes. The source scan and transitive comparison are separate from checking the proof objects.

## Reproduction

Use a clean copy in its own directory with Lean 4.35.0-rc2 and the locked dependencies in lake-manifest.json. No generated objects are bundled. Populate the package cache for the pinned versions before the offline commands. Graph diagnostics are not required for the Lean build.

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
~~~

For an independent project-object directory with local Mathlib dependencies and the pinned checker binaries on PATH:

~~~sh
lake env python3 scripts/replay.py --out /tmp/sharp-new --fresh
lake env python3 scripts/comparator_core.py /tmp/sharp-new
lake env python3 scripts/controls.py /tmp/sharp-new
~~~

The output directory must not already exist. The replay script compiles all 50 modules, checks the 33 axiom lists, optionally replays the whole import closure, and generates Challenge and Solution exports. It runs the default kernel, con-ron and NanoDa directly. The core script calls the official functions from the pinned Linux Lake library against the two exports; the last script runs three negative controls. These **do not replace an isolated end-to-end Comparator run**. On a host supporting the required isolation:

~~~sh
lake comparator --config comparator.json
lake env python3 scripts/replay.py --out /tmp/sharp-isolated --fresh --comparator
~~~

For an upstream definition comparison, supply a directory containing the three exact source files in SOURCES.md to scripts/align.py. For the private metadata check give scripts/metadata.py the directory containing v0.4.schema.json, arxiv-codes.json and msc.json referenced in VERIFICATION.md, using Python 3.11+ with PyYAML and jsonschema.

## Proof map

* TotalDomain, CoverBasics through Sharp: fixed definitions, covering and degree-cutoff arguments, strict numerical criterion.
* CactusDefs through CactusForms: cycles, branches, compression and expansion, tree duality, local marks, complete cactus characterization.
* Paint and FreeRings: two-colour extension and period-four exclusions on arbitrary cycles.
* ThetaDefs, ThetaGeometry, ThetaDegrees, ThetaCycles: disjoint arm interiors, lower and exact internal degrees, pair-cycle residue restrictions.
* ThetaPaint and ThetaIsolation: move the defect to any desired attachment point; prove every theta in a sharp graph spans with no additional edge.
* ThetaUpper and ThetaWords: exclude residue three and prove the matching residue-one lower bound with all endpoint cases.
* ThetaEar, ThetaDichotomy, AllGraphs: an external detour or chord supplies a theta, and a theta has cycles with a common edge; assemble the equivalence.
* QuasiDefs: deletion of a quasi-vertex leaves a tree, so the cactus branch requires at most a single pruning step.

## Attribution

CCR (WOTMCCR) selected the research mandate, validation rules and publication boundaries. OpenAI GPT-6.3 Astra generated the mathematical arguments, formalization, computational tests and report; additional automated review checked the statement and proof independently. No human proof contribution, external acceptance, human peer review or historical priority is implied. All work is private. Public release, registration, correspondence or a PR requires fresh authorization.
