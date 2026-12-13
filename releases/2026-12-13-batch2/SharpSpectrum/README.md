# Which degree sequences admit equality?

A private Lean 4 package on total domination and annihilation · **not submitted or registered**.

The answer is an arithmetic test on a multiset. It needs only positivity, the number of entries, their sum and the counts of ones and threes. It does **not** assume graphicality. It asks whether *some* connected simple realization satisfies γₜ = a+1, not whether every realization does. Once sharpness is known, a = floor((m+ℓ)/2), with m the edge count and ℓ the number of leaves. For n≥11 the maximum number of edges is n−1+floor(n/7), minus one when n mod 7 is 1, 2 or 5.

Start with [the arithmetic test and proof](REPORT.md), [construction and finite diagnostics](CHECKS.md), [verification receipt](VERIFICATION.md) and [prior-work ledger](SOURCES.md). The [structural classification](CLASSIFICATION.md), [cactus argument](CACTUS.md) and [covering inequalities](BOUND.md) are included prerequisites. They are not extra counts of new discoveries.

## Endpoints

All declarations below are in namespace SharpSpectrum in [Solution.lean](Solution.lean).

| Declaration | Meaning |
|---|---|
| degree_sequence | Exactly the degree multisets admitting a sharp realization. |
| parameters | The joint order, edge and leaf spectrum. |
| sizes | All possible edge counts at each order of at least three. |
| maximum | Both an attaining example and an upper bound at every n≥11. |
| wowii299 | UHD Written on the Wall II, Conjecture 299, as a corollary. |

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
lake env python3 scripts/replay.py --out /tmp/spectrum-new --fresh
lake env python3 scripts/comparator_core.py /tmp/spectrum-new
lake env python3 scripts/controls.py /tmp/spectrum-new
~~~

The output directory must not already exist. The replay script compiles all 67 modules, checks the 52 axiom lists, optionally replays the whole import closure, and generates Challenge and Solution exports. It runs the default kernel, con-ron and NanoDa directly. The core script calls the official functions from the pinned Linux Lake library against the two exports; the last script runs three negative controls. These **do not replace an isolated end-to-end Comparator run**. On a host supporting the required isolation:

~~~sh
lake comparator --config comparator.json
lake env python3 scripts/replay.py --out /tmp/spectrum-isolated --fresh --comparator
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
* MarkedStats through DegreeConsequences: uniqueness of the tree marking, leaf supports, necessity and the inequality for #299.
* AddVertex, DegreeBags, HostTree, StemPair and Blossom: realizing positive tree sequences and the two-corona with sharpness certified by disjoint triples.
* TipGraft, GraftProjection, GraftNormal and GraftGrowth: open and closed extensions with projection and exact multiplicities.
* BareRealization, ChordRealization, ProfileIff, RankSpectrum: remaining exceptional witnesses, the realization equivalence, elimination of auxiliary parameters and optimization over ranks.

## Attribution

CCR (WOTMCCR) selected the research mandate, validation rules and publication boundaries. OpenAI GPT-6.3 Astra generated the mathematical arguments, formalization, computational tests and report; additional automated review checked the statement and proof independently. No human proof contribution, external acceptance, human peer review or historical priority is implied. All work is private. Public release, registration, correspondence or a PR requires fresh authorization.
