# Which cacti satisfy the additive-one bound?

Let $g$ be ordinary 2-domination and $a$ the annihilation number. Yue et al. asked which cacti satisfy $g\le a+1$ and which attain equality. On any connected simple cactus with at least two vertices, color the vertices, peel its leaf and cycle blocks and record a net score. No computation of $g$ or $a$ is needed. **The inequality fails exactly when the score reaches three.** One further score-and-loss test decides equality.

The number $B$ of cycles whose length is $1\bmod3$ with at most one vertex of degree two gives a sharp bound even before peeling:
$$g\le a+1+\lfloor B/3\rfloor.$$
The bound is attained for every $B$. Two 23-vertex graphs in the [report](REPORT.md) have identical degree sequences and $B=3$ but different answers. The graph structure, not just a cycle count, matters.

Read the [proof](REPORT.md), [question and related work](SOURCES.md), and [verification record](VERIFICATION.md). These are the **cactus** questions only. No registry submission or human peer review is claimed. The protected Comparator could not complete.

## Try it

The [Python reader](scripts/reduce.py) reads the certified transition table directly from CactusDefs.lean. Run its examples, then check a square with leaves on three corners:

~~~sh
python3 scripts/reduce.py
echo '{"n":7,"edges":[[0,1],[1,2],[2,3],[3,0],[1,4],[2,5],[3,6]]}' | python3 scripts/reduce.py --stdin --trace --root 0
~~~

Repeat with root 1. The hot count and cap-three losses both change; their difference does not. The printed “gap_if_positive” is null if $g\le a$. This is a convenience reader, not a certified executable.

## Proof map

[Solution.lean](Solution.lean) exposes seven declarations under CactusGap, with matching statements in [Challenge.lean](Challenge.lean).

| Name | Claim |
|---|---|
| reduce | At least one completed reduction always exists. |
| class_51 | Every reduction answers the inequality question. |
| class_53 | Every reduction answers the equality question. |
| score | All cap balances, including the order-independent net score. |
| excess | Exact size of a failing gap. |
| rare_bound | The intrinsic geometric bound. |
| rare_sharp | A matching connected cactus at each count, including zero. |

CactusDefs contains the two invariant definitions, graph grammar and transition table, copied in full in Challenge. XCert through XHelp certify the word automaton and its optimization semantics. XLocal through XBlock prove cactus separation and existence of the reductions. XCharge through XBalance give the gluing and charging argument. XRare, XExact, XDual and XTests convert this into structural conclusions. GapTiles through GapDemand supply the chain, and XSquare, XPlate and XSharp prove the cycle count and sharpness. Only Challenge contains intentional placeholders; the proof never imports it.

## Reproduction

Supply the pinned Lean 4.35.0-rc2 toolchain and cached dependencies from lake-manifest.json. With checker binaries on PATH and Python 3.11+:

~~~sh
lake --no-cache build Challenge Solution Axioms
lake env lean -j2 -DwarningAsError=true Axioms.lean
lake env leanchecker -v --fresh Solution
python3 scripts/align.py
lake env python3 scripts/replay.py --out /tmp/cactusgap-new --fresh
lake env python3 scripts/comparator_core.py /tmp/cactusgap-new
lake env python3 scripts/controls.py /tmp/cactusgap-new
~~~

Choose a fresh nonexistent output directory. The Python replay rebuilds the 39 modules, checks 46 axiom lists, replays the import closure, creates the two exports and checks the same solution with three separate kernels. The comparator core script needs this pinned Linux Lake library. The controls change only disposable files and expect seven particular rejections. The optional additional protected export-mode test is:

~~~sh
lake env python3 scripts/replay.py --out /tmp/cactusgap-isolated --fresh --comparator
~~~

This is not the official source-build submission workflow. To check the source fragments, give scripts/align.py the directory with the three [pinned upstream utility files](SOURCES.md). To check the draft metadata, give scripts/metadata.py the folder with v0.4.schema.json, msc.json and arxiv-codes.json; PyYAML and jsonschema are required. The optional scripts/registry.py performs read-only queries and will reflect future changes.

To regenerate the finite tables, compare the two same-size cacti by literal enumeration, or check additional graph6 files:

~~~sh
python3 scripts/build-table.py .
python3 -B scripts/test_examples.py
python3 scripts/atlasg6.py "$DATA/atlas.dat.gz" > /tmp/atlasOrder.g6
python3 -B scripts/test_examples.py /tmp/atlasOrder.g6 "$DATA/graph8c.g6" "$DATA/graph9c.g6"
~~~

Use [McKay's graph archive](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) for the connected graph6 sets and [NetworkX's atlas](https://github.com/networkx/networkx/tree/main/networkx/generators) for atlas.dat.gz. The input digests and diagnostic counts are in [the examples log](verification/cactusgap-examples.log).

No numeric output feeds the Lean proofs. The mathematical derivation and formalization were automated under human-set goals. The independent reviewer is automated, not a human referee.
