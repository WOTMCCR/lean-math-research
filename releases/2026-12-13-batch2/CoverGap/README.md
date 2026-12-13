# High girth and identical neighborhood messages do not determine the gap

Take four sheets and two permutations. If both are the cyclic shift by one, the support is C₄. If the shifts are one and two, the support is K₄. At stride one the two resulting graphs each have **272 vertices, 280 edges and annihilation number 178**. Their 2-domination numbers are **178 and 179**. All round-by-round state multisets still agree.

A second small example crosses **both** decision boundaries. On seven sheets take the three cyclic shift lists (1,1,1), (1,2,2) and (1,2,3). The supports are a 7-cycle, its square and a complete graph, with independence numbers 3, 2 and 1. At stride one each output has 756 vertices, 784 edges and a=494, while g is **494, 495 and 496** respectively. The [independent solver](verification/independent/triple-example.log) also computed these exact answers directly from the original outside-neighbor constraints.

These graphs are connected and bipartite, with degrees one or three. The separation persists at arbitrarily large girth. The construction also yields graph classes where the gap runs through a long interval, and comparison problems whose difficulty persists under both restrictions. The [report](REPORT.md) gives the mathematical reductions, [sources](SOURCES.md) distinguish precedents and the [verification record](VERIFICATION.md) explains exactly what passed.

## Generate the examples

~~~sh
echo '{"permutations":[[1,2,3,0],[1,2,3,0]]}' | python3 scripts/transform.py > c4.json
echo '{"permutations":[[1,2,3,0],[2,3,0,1]]}' | python3 scripts/transform.py > k4.json
echo '{"s":1,"i":3,"R":1}' | python3 scripts/transform.py > interval.json
echo '{"n":3,"edges":[[0,1]],"threshold":2,"epsilon":[1,2],"summary":true}' | python3 scripts/transform.py
python3 -B scripts/test_transform.py
~~~

Use a nonempty list of fixed-point-free permutations on the same set, or parameters s≥1 and 0≤i≤3s for the interval family, or a listed nonempty graph with threshold from zero through n for the clique reduction. Indices are zero-based. Each edge is listed once. In the output, n and m count vertices and edges of the completed graph, not its support. The first core_order vertices are the core; paths come first, then attached rings by sheet and local index. Vertex IDs are not features.

Stride R defaults to one. Alternatively epsilon=[p,q] with 0<p<q computes the exact integer stride from the report for ε=p/q. This is polynomial for fixed p,q but **can generate enormous graphs**. Set summary to true for dimensions only. The command-line emitter refuses more than two million output vertices; the Python iterator has no such software limit.

## Proof map

[Solution.lean](Solution.lean) exposes the six statements paired with [Challenge.lean](Challenge.lean).

| Declaration | What is proved |
|---|---|
| capacity | Order, size, subcubic degree bound and exact core dissociation number. |
| transfer | Formulas for both invariants and the exact balance identity. |
| recognition | Exact and threshold comparison equivalences at n=3k+3. |
| shape | Degree set, bipartition, size and preservation of connectivity. |
| indistinguishable | Every anonymous multiset recursion has the same histograms after rewiring. |
| girth | Every nonempty induced subgraph of minimum degree two or more has ≥6R−2 vertices. |

CDomain defines the graph and the message recursion with X : Type. CLocal and CMath establish the finite path/ring calculations. CLift, CRows, CComplete and CMsg compare the neighbor counts and messages. The solver does not import the challenge. The two preprocessing families, growth and machine-complexity corollaries in the report are **not** separate Lean statements. There is no planarity or radius-four claim for this construction.

## Reproduction

Supply the pinned Lean 4.35.0-rc2 toolchain and cached dependencies from lake-manifest.json. With checker binaries on PATH and Python 3.11+:

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
lake env python3 scripts/replay.py --out /tmp/covergap-new --fresh
lake env python3 scripts/comparator_core.py /tmp/covergap-new
lake env python3 scripts/controls.py /tmp/covergap-new
~~~

Choose a fresh nonexistent output directory. The Python replay rebuilds the 10 modules, checks 136 axiom lists, replays the import closure, creates the two exports and checks the same solution with three separate kernels. The comparator core script needs this pinned Linux Lake library. The controls change only disposable files and expect seven particular rejections. The optional additional protected export-mode test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/covergap-isolated --fresh --comparator
~~~

This is not the official source-build submission workflow. To check the source fragments, give scripts/align.py the directory with the three [pinned upstream utility files](SOURCES.md). To check the draft metadata, give scripts/metadata.py the folder with v0.4.schema.json, msc.json and arxiv-codes.json; PyYAML and jsonschema are required. The optional scripts/registry.py performs read-only queries and will reflect future changes.

No computation outside Lean is a proof input. The mathematical development, formalization and independent checks were automated under human-set goals. The separate reviewer here is an independent automated process, not a human referee. No Palomar acceptance or protected end-to-end completion is claimed.

