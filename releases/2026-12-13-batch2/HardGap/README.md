# Annihilation is easy to compute. Is comparing 2-domination to it easy?

**No, unless P=NP.** For ordinary 2-domination g and annihilation a, recognizing g≤a+1 is NP-complete and recognizing g=a+1 is DP-complete. The reductions give connected, bipartite, 2-degenerate graphs with radius at most four. At each nonzero source order the entire output degree multiset can be the same, regardless of input edges and admissible threshold.

As a concrete example, the three input graphs on three vertices with zero edges, one edge, or three edges at threshold 2 yield outputs with the **same** 441 degrees and a=306. Their g values are 308, 307 and 306 respectively. Thus even which side of the threshold one is on can be hidden from the degree list.

Read the [mathematical proof](REPORT.md), [question and prior work](SOURCES.md) and [verification record](VERIFICATION.md). The Lean core proves the exact finite transformations. The complexity statements additionally use standard source theorems and explicit algorithmic arguments in the report; they are not claims of formalized Turing-machine complexity. The result concerns recognition and does not give a structural classification.

## Try the construction

~~~sh
echo '{"n":3,"edges":[[0,1]],"threshold":2}' | python3 scripts/transform.py > graph.json
echo '{"n":3,"edges":[[0,1]],"threshold":2,"pad":true}' | python3 scripts/transform.py > padded.json
echo '{"n":5,"sets":[[0,2,3],[1,4],[0,2,3]],"k":1}' | python3 scripts/transform.py > family.json
python3 -B scripts/test_transform.py
~~~

The encoder reads one JSON object with zero-based labels. The graph input uses the ordered-pair switch and optionally the order-only preliminary padding; the family input uses a nonnegative integer k and sets with at least two distinct points each. Repeated sets are preserved. In the output graph, labels[i] describes vertex i, center identifies the hub and edges is an undirected edge list. The convenience encoder constructs the graph without solving either optimization problem. The example tests enumerate small source instances only, not subsets of the much larger output graph.

## Proof map

[Solution.lean](Solution.lean) exposes six public statements with counterparts in [Challenge.lean](Challenge.lean).

| Declaration | Content |
|---|---|
| transfer | Exact g and a formulas in terms of an arbitrary hitting-set instance. |
| recognition | Simultaneous preservation of threshold and equality answers. |
| shape | Order, size, connectivity, bipartition, radius and degeneracy for pairs. |
| coding | The switch uses pairs only and has hitting number n+2−ω. |
| common_profile | Complete degree multiset independent of source incidence at fixed n and k. |
| from_clique | Exact affine identity and both comparisons for input threshold r≤n. |

HDomain contains the common definitions, including the graph, the meaning of k-domination and annihilation, and the switch. HSum through HSparse count vertices, degrees and edges and prove the graph constraints. HAnn computes annihilation. HHit, HLower and HUpper transfer the hitting number in both directions. HRead, HSwitch, HBalance and HProfile prove the clique coding and invariance of all degree multiplicities. The proof never imports Challenge.

## Reproduction

Supply the pinned Lean 4.35.0-rc2 toolchain and cached dependencies from lake-manifest.json. With checker binaries on PATH and Python 3.11+:

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
lake env python3 scripts/replay.py --out /tmp/hardgap-new --fresh
lake env python3 scripts/comparator_core.py /tmp/hardgap-new
lake env python3 scripts/controls.py /tmp/hardgap-new
~~~

Choose a fresh nonexistent output directory. The Python replay rebuilds the 17 modules, checks 63 axiom lists, replays the import closure, creates the two exports and checks the same solution with three separate kernels. The comparator core script needs this pinned Linux Lake library. The controls change only disposable files and expect seven particular rejections. The optional additional protected export-mode test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/hardgap-isolated --fresh --comparator
~~~

This is not the official source-build submission workflow. To check the source fragments, give scripts/align.py the directory with the three [pinned upstream utility files](SOURCES.md). To check the draft metadata, give scripts/metadata.py the folder with v0.4.schema.json, msc.json and arxiv-codes.json; PyYAML and jsonschema are required. The optional scripts/registry.py performs read-only queries and will reflect future changes.

No computation outside Lean is a proof input. The mathematical development, formalization and independent checks were automated under human-set goals. The separate reviewer here is an independent automated process, not a human referee. No Palomar acceptance or protected end-to-end completion is claimed.

