# TwoGap: the exact gap at every cycle rank

Private Lean 4 project. Over all connected finite simple graphs of order at least two and rank $c=m+1-n$, **the maximum of $\gamma_2-a$ is $1+\lfloor c/3\rfloor$**. The explicit chain realizing it has $6c+2$ vertices, $7c+1$ edges, $2c+2$ leaves and $4c$ degree-three vertices. At rank zero it is the single edge. This is ordinary 2-domination, not total domination. The result is neither a first disproof of the old conjecture nor a characterization of every equality graph.

Start with the [research report](REPORT.md), [source comparisons](SOURCES.md) and [verification record](VERIFICATION.md). The immutable Lean core was rebuilt independently with all three direct export checkers and both transitive kernel replays passing. **Protected end-to-end Comparator remains blocked by the host. No registry submission was made.**

## Proof map

[Solution.lean](Solution.lean) exposes five declarations under TwoDomination, with exact matching statements in [Challenge.lean](Challenge.lean).

| Name | Statement |
|---|---|
| cyclomatic_bound | Upper bound on all connected graphs, $n\ge2$. |
| attainment | An actual connected graph on $6c+2$ vertices attaining the bound at each rank. |
| degree_cap | $n+d\gamma_2\le dn+\sum_v(\deg(v)-d)_++2$ for any integer $d\ge2$. |
| leaf_edge | $2\gamma_2\le m+\ell+1$ for $\ell$ leaves. |
| cutoff_refinement | $d(\gamma_2-a-1)\le c$ at any qualifying cutoff $d\ge3$. |

GapDomain imports Mathlib and reproduces the pinned definitions; GapTools, GapArcs and GapOrder implement the connected order and degree accounting. GapLedger, GapKeep, GapOmit and GapCap implement the reverse frontier. GapColor and GapUpper finish the upper bound. GapTiles, GapEdges, GapShape and GapDemand construct and verify the square family. Only Challenge has deliberate placeholders. Neither the solution nor its transitive imports use them.

## Reproduction

Supply the pinned Lean 4.35.0-rc2 toolchain and cached dependencies from lake-manifest.json. With checker binaries on PATH and Python 3.11+:

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
lake env python3 scripts/replay.py --out /tmp/twogap-new --fresh
lake env python3 scripts/comparator_core.py /tmp/twogap-new
lake env python3 scripts/controls.py /tmp/twogap-new
~~~

Choose a fresh nonexistent output directory. The Python replay rebuilds the 17 modules, checks 25 axiom lists, replays the import closure, creates the two exports and checks the same solution with three separate kernels. The comparator core script needs this pinned Linux Lake library. The controls change only disposable files and expect five particular rejections. The optional additional protected export-mode test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/twogap-isolated --fresh --comparator
~~~

This is not the official source-build submission workflow. To check the source fragments, give scripts/align.py the directory with the three [pinned upstream utility files](SOURCES.md). To check the draft metadata, give scripts/metadata.py the folder with v0.4.schema.json, msc.json and arxiv-codes.json; PyYAML and jsonschema are required. The optional scripts/registry.py performs read-only queries and will reflect future changes.

For the optional exact computational checks, use the connected graph6 sets at [McKay's small graph archive](https://users.cecs.anu.edu.au/~bdm/data/graphs.html), and atlas.dat.gz from [the NetworkX small-graph atlas](https://github.com/networkx/networkx/tree/main/networkx/generators). Check [fixtures.sha256](verification/fixtures.sha256) first. From this project directory set DATA to the directory of those four files.

~~~sh
g++ -std=c++17 -O3 scripts/gapcheck.cpp -o /tmp/twogap-check
(cat "$DATA/graph8c.g6" "$DATA/graph9c.g6"; gzip -dc "$DATA/graph10c.g6.gz") | /tmp/twogap-check
python3 verification/independent/ledger-and-chain.py "$DATA"
~~~

The independent C++ checks in verification/independent use the same graph6 stream. No numeric output feeds the Lean proofs. The model performed the derivation and formalization under human-set goals. The additional reviewer is automated, not a human referee.
