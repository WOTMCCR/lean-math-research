# Three different answers on graphs that look identical to color refinement

Consider connected bipartite graphs with **399 vertices and 449 edges**. In one explicit family the annihilation number is 281 for all three graphs. The minimum size of a 2-dominating set is 281, 282 or 283 respectively. No number of rounds of anonymous multiset updates can tell the three graphs apart.

This scales: for every s≥1, a single color-refinement class of order 375s+24 realizes **all 2s+1 gaps from 1−s through 1+s**. Every graph is 2-degenerate and has radius at most four. A second construction encodes CLIQUE and EXACT CLIQUE while maintaining indistinguishability across every admissible instance of the same source order.

Read the [proof](REPORT.md), [prior work](SOURCES.md) and [verification record](VERIFICATION.md). Lean proves the finite encoding, graph restrictions, equality of state multisets and full interval family. The NP- and DP-completeness consequences, source padding and estimator bound are mathematical deductions, not machine-model formalizations.

## Generate the examples

~~~sh
for i in 0 1 2; do
  printf '{"t":2,"i":%s,"k":7}\n' "$i" | python3 scripts/transform.py > "example-$i.json"
done
echo '{"n":3,"edges":[[0,1]],"threshold":2,"pad":true}' | python3 scripts/transform.py > padded.json
python3 -B scripts/test_transform.py
~~~

The first mode uses t six-point blocks, i of triangle type, and parameter k. The second mode reads a zero-based simple graph and a threshold from zero to n. For n≥1 set pad to true to obtain a common class even when the threshold varies. Without padding n must be at least two. All edge lists are undirected. The auxiliary labels are for checking the construction; **never** give them to a classifier testing this claim. The statement concerns unlabeled graphs.

## Proof map

[Solution.lean](Solution.lean) exposes the six statements paired with [Challenge.lean](Challenge.lean).

| Declaration | What is proved |
|---|---|
| coding | The indexed-pair representation exists. |
| balance | All rows have size two, the point frequencies agree, and the hitting number encodes clique number. |
| shape | Connectivity, bipartition, center and degeneracy. |
| recognition | Exact affine identity and both threshold and equality tests. |
| indistinguishable | Every anonymous multiset update has matching state histograms at every round. |
| interval | One family with a full consecutive range of exact values. |

The H modules prove the underlying incidence-graph reduction. WDomain specifies the switches and the multiset recursion. WPairs, WHit and WRegular prove shape of the rows, the hitting relation and balanced frequencies. WMessages, WQuot and WBlind establish the common partition argument. WSix and WRange build the interval.

## Reproduction

Supply the pinned Lean 4.35.0-rc2 toolchain and cached dependencies from lake-manifest.json. With checker binaries on PATH and Python 3.11+:

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
lake env python3 scripts/replay.py --out /tmp/refinegap-new --fresh
lake env python3 scripts/comparator_core.py /tmp/refinegap-new
lake env python3 scripts/controls.py /tmp/refinegap-new
~~~

Choose a fresh nonexistent output directory. The Python replay rebuilds the 25 modules, checks 94 axiom lists, replays the import closure, creates the two exports and checks the same solution with three separate kernels. The comparator core script needs this pinned Linux Lake library. The controls change only disposable files and expect seven particular rejections. The optional additional protected export-mode test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/refinegap-isolated --fresh --comparator
~~~

This is not the official source-build submission workflow. To check the source fragments, give scripts/align.py the directory with the three [pinned upstream utility files](SOURCES.md). To check the draft metadata, give scripts/metadata.py the folder with v0.4.schema.json, msc.json and arxiv-codes.json; PyYAML and jsonschema are required. The optional scripts/registry.py performs read-only queries and will reflect future changes.

No computation outside Lean is a proof input. The mathematical development, formalization and independent checks were automated under human-set goals. The separate reviewer here is an independent automated process, not a human referee. No Palomar acceptance or protected end-to-end completion is claimed.

