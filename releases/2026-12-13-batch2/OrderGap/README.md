# OrderGap: three simultaneous minima for ordinary 2-domination minus annihilation

For $r\ge0$, a connected finite simple graph of order at least two with gap $\gamma_2-a\ge r+1$ needs at least **$18r+2$ vertices, $21r+1$ edges and cycle rank $3r$**. One graph meets all three bounds. At gap two, for instance, the minimum is 20 vertices, 22 edges and rank three. This is not a claim about all exact orders or a characterization of every equality case.

Start with the [research report](REPORT.md), [source comparisons](SOURCES.md) and [verification record](VERIFICATION.md). This is a private project, not a registry submission. Host restrictions prevented an end-to-end protected Comparator pass.

## Proof map

[Solution.lean](Solution.lean) exposes five declarations under TwoGapOrder, matched by [Challenge.lean](Challenge.lean).

| Name | Statement |
|---|---|
| order_bound | $18\gamma_2\le18a+n+16$. |
| minimum_parameters | Lower bounds on order, size and cycle rank from a gap of at least $r+1$. |
| joint_attainment | One connected witness meeting all three minima, with both invariants exact. |
| budget_iff | Exact feasibility criterion with all three upper budgets. |
| critical_capacity | The marked-vertex packing inequality with the cap-three weights 4, 9, 14. |

The 14 Gap modules include the rank envelope and chain construction. OEdges through OIslets set up the marked cut and packing calculus. OThree through OThreeEnd prove the cap-three bound, OMid through OMidEnd prove the intermediate-cap estimates, and OWide gives the remaining caps. OActual, OUpper and OProfile apply the estimates, including simultaneous attainment. Only Challenge has deliberate placeholders. No solution import depends on them.

## Reproduction

Supply the pinned Lean 4.35.0-rc2 toolchain and cached dependencies from lake-manifest.json. With checker binaries on PATH and Python 3.11+:

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
lake env python3 scripts/replay.py --out /tmp/ordergap-new --fresh
lake env python3 scripts/comparator_core.py /tmp/ordergap-new
lake env python3 scripts/controls.py /tmp/ordergap-new
~~~

Choose a fresh nonexistent output directory. The Python replay rebuilds the 43 modules, checks 37 axiom lists, replays the import closure, creates the two exports and checks the same solution with three separate kernels. The comparator core script needs this pinned Linux Lake library. The controls change only disposable files and expect six particular rejections. The optional additional protected export-mode test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/ordergap-isolated --fresh --comparator
~~~

This is not the official source-build submission workflow. To check the source fragments, give scripts/align.py the directory with the three [pinned upstream utility files](SOURCES.md). To check the draft metadata, give scripts/metadata.py the folder with v0.4.schema.json, msc.json and arxiv-codes.json; PyYAML and jsonschema are required. The optional scripts/registry.py performs read-only queries and will reflect future changes.

For the optional exact computational checks, use the connected graph6 sets at [McKay's small graph archive](https://users.cecs.anu.edu.au/~bdm/data/graphs.html); check [fixtures.sha256](verification/fixtures.sha256) first. From this project directory set DATA to the directory of those three graph6 files and atlas.dat.gz from [NetworkX](https://github.com/networkx/networkx/tree/main/networkx/generators).

~~~sh
g++ -std=c++17 -O3 scripts/gapcheck.cpp -o /tmp/ordergap-check
(cat "$DATA/graph8c.g6" "$DATA/graph9c.g6"; gzip -dc "$DATA/graph10c.g6.gz") | /tmp/ordergap-check
g++ -std=c++17 -O3 scripts/marked.cpp -o /tmp/ordergap-marked
cat "$DATA/graph8c.g6" "$DATA/graph9c.g6" | /tmp/ordergap-marked
python3 verification/independent/marked-and-budget.py "$DATA/atlas.dat.gz"
~~~

No numeric output feeds the Lean proofs. The model performed the derivation and formalization under human-set goals. The additional reviewer is automated, not a human referee.
