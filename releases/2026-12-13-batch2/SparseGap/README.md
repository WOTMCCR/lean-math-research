# Two domination tests remain hard even with very long cycles

Let g be ordinary 2-domination and a the annihilation number. Testing **g≤a+1 is NP-complete**, and testing **g=a+1 is DP-complete**. The reductions give connected bipartite graphs with only degrees one and three, and with girth at least U^(1−ε) for any fixed rational 0<ε<1, U being the output order. The first test remains NP-complete even with planarity required. This answers a recognition question, not a structural classification.

The main idea is that, after completing a subcubic core with private leaves, the vertices one may drop from a 2-dominating set are exactly the dissociation sets of the core. The extra rings calibrate the degree budget. This does **not** say that computing the dissociation number is a new hard problem.

Read [the proof](REPORT.md), [original questions and related work](SOURCES.md), and [checks and limits](VERIFICATION.md). The six finite theorems are Lean-verified. The computational complexity, plane embeddings, source preprocessing and output-size exponents are additional mathematical arguments in the report.

## Try it

~~~sh
echo '{"mode":"board","n":2,"edges":[[0,1]],"threshold":1,"R":1}' | python3 scripts/transform.py > graph.json
echo '{"mode":"clique","n":3,"edges":[[0,1]],"threshold":2}' | python3 scripts/transform.py > normalized.json
echo '{"mode":"connected-planar","n":2,"edges":[[0,1]],"threshold":1}' | python3 scripts/transform.py > planar.json
python3 -B scripts/test_transform.py
~~~

Inputs use zero-based labels. In board mode the listed edges may repeat; the threshold is k for independence. If t is omitted the program uses the calibrated value, which must be nonnegative. The optional root and stride R default to 0 and 1 respectively. In clique mode the source is a simple graph and the threshold is r for CLIQUE or EXACT CLIQUE. The connected-planar mode expects a connected simple planar subcubic input with at least two vertices, and a threshold for independence. It does not verify planarity; the caller supplies that promise. Output includes the graph order and the undirected edge list. Core labels first run through paths, then cycles, each in increasing position. The leaf labels follow. The normalized output may be much larger than the source, particularly if R is large.

## Proof map

[Solution.lean](Solution.lean) exposes six theorems corresponding to [Challenge.lean](Challenge.lean). The proof does not import Challenge.

| Endpoint | Content |
|---|---|
| capacity | Core order, size, maximum degree and exact maximum dissociation size. |
| transfer | Both invariant formulas after completion and the linear identity for calibration. |
| recognition | The two comparisons are equivalent to the independence tests for the calibrated t. |
| shape | Bipartition, allowed degrees, leaves and edges, connectedness for connected sources. |
| common_profile | Exact degree multiset independent of input incidences and root. |
| girth | Every nonempty induced subgraph of minimum degree two or more has at least 6R−2 vertices. |

SDomain defines a board. SLocal, SRows, SSize handle geometry and counts. SWords, SScores, SHigh, SPick and SDiss prove upper and lower bounds for dissociation. SComplete, SConnect, SAnnihilate, SLift and SAccount analyze completion by leaves. SSegment, SRing, SPort and SGirth prove the induced-subgraph guarantee.

## Reproduction

Supply the pinned Lean 4.35.0-rc2 toolchain and cached dependencies from lake-manifest.json. With checker binaries on PATH and Python 3.11+:

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
lake env python3 scripts/replay.py --out /tmp/sparsegap-new --fresh
lake env python3 scripts/comparator_core.py /tmp/sparsegap-new
lake env python3 scripts/controls.py /tmp/sparsegap-new
~~~

Choose a fresh nonexistent output directory. The Python replay rebuilds the 21 modules, checks 116 axiom lists, replays the import closure, creates the two exports and checks the same solution with three separate kernels. The comparator core script needs this pinned Linux Lake library. The controls change only disposable files and expect seven particular rejections. The optional additional protected export-mode test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/sparsegap-isolated --fresh --comparator
~~~

This is not the official source-build submission workflow. To check the source fragments, give scripts/align.py the directory with the three [pinned upstream utility files](SOURCES.md). To check the draft metadata, give scripts/metadata.py the folder with v0.4.schema.json, msc.json and arxiv-codes.json; PyYAML and jsonschema are required. The optional scripts/registry.py performs read-only queries and will reflect future changes.

No computation outside Lean is a proof input. The mathematical development, formalization and independent checks were automated under human-set goals. The separate reviewer here is an independent automated process, not a human referee. No Palomar acceptance or protected end-to-end completion is claimed.

