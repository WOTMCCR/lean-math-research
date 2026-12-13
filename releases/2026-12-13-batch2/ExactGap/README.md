# ExactGap: how one extra vertex can destroy a gap

Let $g$ be ordinary 2-domination and $a$ annihilation. Over connected simple graphs with exactly $n\ge2$ vertices the largest $g-a$ is $\lfloor(n+16)/18\rfloor$, **minus one at 21, 39, 57, ...**. The proof also determines the sparsest graph at every feasible positive gap and identifies all minimum-order examples structurally.

| Exact order | Maximum gap | Fewest edges attaining it | Fewest independent cycles |
|---:|---:|---:|---:|
| 19 | 1 | 18 | 0 |
| 20 | 2 | 22 | 3 |
| 21 | 1 | 20 | 0 |
| 22 | 2 | 25 | 4 |
| 23 | 2 | 25 | 3 |

Read the [report](REPORT.md), [prior art and sources](SOURCES.md) and [verification record](VERIFICATION.md). This is not a registry submission. The protected Comparator could not complete.

## Proof map

[Solution.lean](Solution.lean) exposes six declarations under ExactGap, matched by [Challenge.lean](Challenge.lean).

| Name | Claim |
|---|---|
| order_bound | Sharp upper bound including the exceptional congruence. |
| order_maximum | Maximum attained by a connected graph at every fixed order. |
| sparsest_witness | Graph of exact requested positive gap and minimum rank. |
| fixed_budget_iff | Necessary and sufficient conditions at exact order with upper bounds on size and cycle rank. |
| minimal_graphs | Every extremal graph at minimum order consists of the specified squares and leaves. Excludes the following order. |
| marked_rigidity | Rigidity of potential at least three on arbitrary labeled connected instances. |

GapDomain through GapDemand prove the cycle-rank envelope and supply the chain. OEdges through OProfile prove the earlier joint order/size/rank constraints. ETile through ERigid prove robustness and the equality condition. EAllowance through EThreshold exclude intermediate and high cutoffs near equality. ECount, EDemand, EClass and EMarkedEnd give both directions of the structural conclusions. ERows through EPad build the triangle extension. ERank proves its extra cycle is unavoidable at the second step. EFan through ESpectrum construct sparse witnesses and give all remaining cases, including orders 2–4. Only Challenge contains intentional placeholders; no solution imports it.

## Reproduction

Supply the pinned Lean 4.35.0-rc2 toolchain and cached dependencies from lake-manifest.json. With checker binaries on PATH and Python 3.11+:

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
lake env python3 scripts/replay.py --out /tmp/exactgap-new --fresh
lake env python3 scripts/comparator_core.py /tmp/exactgap-new
lake env python3 scripts/controls.py /tmp/exactgap-new
~~~

Choose a fresh nonexistent output directory. The Python replay rebuilds the 71 modules, checks 66 axiom lists, replays the import closure, creates the two exports and checks the same solution with three separate kernels. The comparator core script needs this pinned Linux Lake library. The controls change only disposable files and expect seven particular rejections. The optional additional protected export-mode test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/exactgap-isolated --fresh --comparator
~~~

This is not the official source-build submission workflow. To check the source fragments, give scripts/align.py the directory with the three [pinned upstream utility files](SOURCES.md). To check the draft metadata, give scripts/metadata.py the folder with v0.4.schema.json, msc.json and arxiv-codes.json; PyYAML and jsonschema are required. The optional scripts/registry.py performs read-only queries and will reflect future changes.

For 47 concrete exact examples, including both three-square arrangements at order 20, run:

~~~sh
python3 scripts/witnesses.py
~~~

The exploratory marked-skeleton screen uses the connected graph6 set at [McKay's archive](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) and atlas.dat.gz from [NetworkX](https://github.com/networkx/networkx/tree/main/networkx/generators). Put both in the directory DATA, then:

~~~sh
g++ -std=c++17 -O3 scripts/order-seeds.cpp -o /tmp/exactgap-seeds
(python3 scripts/atlasg6.py "$DATA/atlas.dat.gz"; cat "$DATA/graph8c.g6") | /tmp/exactgap-seeds
~~~

No numeric output feeds the Lean proofs. The mathematical derivation and formalization were automated under human-set goals. The independent reviewer is automated, not a human referee.
