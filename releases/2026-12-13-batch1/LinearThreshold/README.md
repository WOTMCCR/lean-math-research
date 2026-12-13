# Linear hypergraphs violating the transversal bound from uniformity 33 onwards

Private, unsubmitted Lean 4 package. The problem asks for the least uniformity at which a linear hypergraph can have $(k+1)\tau>n+m$. **This supplies an upper bound of 33, not an exact minimum.** It gives a whole tail of failures, not just an isolated instance.

For every $k\ge33$ there are arbitrarily large linear $k$-uniform hypergraphs with $r=\min(\lfloor k/2\rfloor,\lfloor(k+26)/3\rfloor)$ parallel classes in which every transversal $D$ satisfies

$$245(k+1)|D|>246(n+m).$$

Each vertex is in exactly one edge of each class. The result is an existence proof, not a supplied incidence matrix of the enormous examples.

Read the [mathematical manuscript](REPORT.md), [sources and limitations](SOURCES.md), and [verification receipt](VERIFICATION.md). The exact [challenge](Challenge.lean) uses ordinary finite sets and Mathlib only, with three deliberate placeholders. The [solution](Solution.lean) is independent of the challenge module; no placeholder is in its proof closure. The three public endpoints in namespace LinearTransversals are:

| Lean name | Statement |
|---|---|
| every_k_from_33 | The uniform tail and strict relative factor above; the number of rows per class can exceed any specified lower bound. |
| resolvable_33 | For every $N\ge 2^{26}$, a regular resolvable family with $5610N$ vertices, $2720N$ edges and $\tau>246N$. |
| finite_criterion | General sufficient finite integer test for a prescribed number of parallel classes and blocks. |

## Reproduce

Use a clean directory with Lean 4.35.0-rc2 and the nine dependency revisions in lake-manifest.json. Supply a local cache for those exact versions before the offline steps. All paths below are relative to this directory.

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
python3 scripts/parameters.py
~~~

For a second empty project-output directory with the pinned checker binaries on PATH, use Python 3.11 or later:

~~~sh
lake env python3 scripts/replay.py --out /tmp/linear-new --fresh
lake env python3 scripts/comparator_core.py /tmp/linear-new
lake env python3 scripts/controls.py /tmp/linear-new
~~~

Choose a path which does not yet exist. Replay builds 19 modules, checks 25 axiom lists, replays the full import closure with --fresh, regenerates the two exports and runs three checkers directly. The core comparison script uses the pinned Linux Lake shared library. The controls use temporary changes and require four specific rejections. On a compatible isolated host, the additional sandbox test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/linear-isolated --fresh --comparator
~~~

This local export test does not take the place of the protected source-build submission workflow. See [the actual outcomes](VERIFICATION.md). For the offline draft metadata check, run scripts/metadata.py with the directory of the three public schema/taxonomy files as its argument; install PyYAML and jsonschema in the checking environment if not present. No generated exports, binaries or caches accompany the package.

## Proof map

* WestBasics, WestSwitch, WestLegal: bound the proportion of permutations which avoid all previously used pairs.
* WestOrbit, WestWeights, WestSelect, WestGeometry: average survival over permutations, bound a coefficient by a product of nonnegative weights, select legal classes, and prove linearity, regularity and the claimed resolution.
* WestMode, WestCompression, WestNumbers, WestApply: binomial lower bound, compressed exact arithmetic, scale control and the 33-uniform instance.
* WestBernoulli, WestScale, WestLarge, WestClaim, WestAll: uniform bounds on large powers, finite table, and the proof for every larger uniformity.

The model performed the derivation, computation and formalization under human-set goals. The additional review is by an automated agent, not a human referee. Nothing in this package is a public registration or an assertion of first priority.
