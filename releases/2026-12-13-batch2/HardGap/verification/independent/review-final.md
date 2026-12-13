# Independent review: HardGap (ordinary 2-domination)

Mathematical freeze `dd644a1c4afecf4bf56d42965442e94da10b4416`, project `work/2026-12-13/projects/HardGap`, tree `0368f95ca8e3702194a913e864138122f189f990`. Independent automated review, 13 December 2026 UTC. Only this exact finite construction is reviewed here, not a future subcubic or planar variant. No human refereeing, priority determination or registry submission is implied.

## Exact theorem and question scope

Write g for ordinary 2-domination (only vertices outside the selected set need two retained neighbors) and a for annihilation (a smallest-degree prefix with maximum length and sum at most the number of edges). The four Lean definitions agree with [Formal Conjectures at the pinned SimpleGraph revision](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph). The relevant original question is Yue et al., [2020 journal paper](https://doi.org/10.1016/j.disc.2019.111707), [§5 Problems 5.2 and 5.3](https://arxiv.org/pdf/1904.12141#page=13). Both questions ask for characterization; the latter also has a separately stated cactus question. HardGap gives an efficiency barrier for general recognition, **not** a structural characterization. It neither addresses total domination nor contradicts the specialized cactus rule. The original paper already uses decorated squares in its unbounded-gap counterexamples; that motif and already known CLIQUE/EXACT CLIQUE completeness are not novel claims.

| Exported theorem | Exact statement checked |
|---|---|
| `transfer` | For a labelled incidence family P of lines of size at least two (repetitions allowed), names L=leaf count and t=square count, and k any natural, the particular graph has g=L+2t+tau(P) and a+1=L+2t+k. |
| `recognition` | g≤a+1 iff tau≤k, and g=a+1 iff tau=k. |
| `shape` | Exact order/edge count, simple and connected, explicit bipartition, one specific hub from which walks of length at most 4 reach every vertex; additionally 2-degenerate if every line has size exactly two. |
| `coding` | For every source order n, such labels exist, and for every choice of bijective labels and source simple graph, every encoded line has two points and tau+omega(G)=n+2. |
| `common_profile` | For G and H of the same source order with the same chosen labels and k, the output degree **multisets**, including multiplicities, are equal. |
| `from_clique` | For 0≤r≤n and k=n+2−r the graph J satisfies g(J)+omega(G)=a(J)+1+r and each of the two clique tests is equivalent to the corresponding annihilation test. |

The Lean theorem proves a finite map and these identities. Binary input formats, polynomial-time computation, padding to a threshold determined by size, NP/DP membership and textbook source completeness are ordinary deductions in the prose, **not** formalized complexity-theory theorems in this core.

## Mathematical adversarial review

**Calibration, including edge cases.** For P with n points, m indexed lines and s incidences let N=n+3k, t=n+s+3 and L=2N+m+2+3t. Give a hub and each of the N point vertices two leaves. Each indexed line gets its own vertex y attached to its indicated real points and a private leaf; repeated lines remain different vertices in a simple graph. Each square has three leaf-bearing corners and the remaining port attached to the hub. There are L+N+m+4t+1 vertices and M=L+N+s+5t=L+3(2t+k−1) edges. All nonleaves have degree at least three (the line condition is essential here), and at least 4t+3k of them have degree exactly three. There is sufficient edge budget for the L leaves, followed by exactly 2t+k−1 degree-three entries, with enough such vertices and no slack for another. Thus a=L+2t+k−1 even at k=0. Empty ground and line index sets are allowed when consistent with the line condition; t≥3 always. The formal statements avoid using truncated subtraction to state the final exact identity.

**Ordinary domination.** All leaves are forced. Any three omissions in a square leave a corner with two omitted square neighbors and at most one additional neighbor, which is impossible; the two neighbors of the port can instead be selected and suffice for the square. Selecting a minimum hitting set among the real point vertices dominates every omitted line vertex together with its leaf. Hub and point vertices may be omitted because they each have two leaves. Conversely, for a 2-dominating set, an omitted line vertex must see at least one selected real point because its only other neighbor is the one leaf. For each selected line vertex choose one point in its line, adding at most one newly selected point per such vertex. Together with the selected real points this is a hitting set, hence the count outside the forced leaves and the square contributions is at least tau. Selected dummies or the hub can only raise this count; the argument does not require the original solution to omit them.

**Geometry and degeneracy.** All edges bridge the indicated bipartition (hub opposite x and square port, y opposite x; leaf opposite its parent). The farthest private square leaves are four edges from the hub. When every line has two points, first peel all leaves, then all y (now degree two), then all x (now adjacent only to the hub), then nonport corners and ports, finally the hub. This is precisely the arbitrary induced-subgraph degeneracy condition in Lean: take the first vertex of any nonempty induced subset in that order. Do not generalize the degeneracy statement to larger lines: three repeated triples already leave a K3,3 on three real points and the three line vertices. The rank-two condition means a rank-at-most-two family in which singleton lines are disallowed, not degree at most two in the output. Degree is unbounded (not subcubic) and no planarity assertion is made.

**Profile switch and two anchors.** A source graph on n vertices is encoded by two disjoint pairs consisting of an anchor and its private partner, and two indexed lines for each of all n² ordered pairs (i,j), including both orders and (i,i). For a distinct nonedge the lines are {i,j} and {p,q}; otherwise they are {i,p} and {j,q}. This keeps exactly one appearance of each designated original endpoint and one appearance of each anchor per switch. The diagonal is in the second branch, giving the *same original point twice across two indexed lines*, not an illegal singleton line. The base pairs force two selections outside the originals. A hitting set's unselected originals are a clique, giving tau≥n+2−omega; conversely choose both anchors and all originals outside a maximum clique, giving the reverse bound. Replacing labels by bijections preserves lines and their incidence counts; a fixed canonical bijection can be chosen without optimization. At fixed n and k the original point degrees are 3+2n, the anchors each have degree 4+n², the partners each have degree 4, and the number of degree-three line vertices, dummies and square corners, and the numbers and degrees of the hub and leaves, depend only on n and k. Thus equal degree **multisets** (not isomorphic graphs) and equal annihilation values are consistent with all three recognition outcomes.

**Padding and encoding bounds.** For nonempty n and valid 0≤r≤n, join n−r new vertices into a clique and to all old vertices, *then* add r vertices isolated from all the vertices including these new ones. The padded graph has order 2n and clique number omega+n−r (a clique using an isolated vertex cannot improve upon a nonempty old clique). The trivial empty case with a valid threshold is n=r=0, handled directly; its empty padded graph has clique number zero. The padded threshold is n, so the final graph depends on n alone as far as degree multiplicities are concerned. As an independently derived sanity check, the padded output order is 128n²+29n+114, strictly increasing; thus the uniform polynomial family can be indexed from the output order itself. This is a family of profiles over growing input sizes, not hardness on a single finite profile. The reductions can start with conventional explicitly represented graphs, so the quadratic number of output vertices and edges is polynomial in the written input. For threshold/exact clique, values r>n first map to a fixed valid no-instance (e.g. two isolated vertices, threshold 2), so a huge binary integer never turns into linearly many padding vertices. General hitting-set k>n yields immediate yes for the threshold and no for the exact problem, since all lines have at least two members and selecting all n hits them. The unrestricted universal finite theorem for k does not by itself claim bit-polynomial running time at arbitrary binary k.

**Complexity boundary and primary prior work.** Karp's [1972 original paper](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) supplies CLIQUE, whose size-r complete subgraph test is equivalent to omega≥r. Papadimitriou and Yannakakis [1984, §2 Theorem 1](https://doi.org/10.1016/0022-0000(84)90068-0) supply **EXACT CLIQUE** (largest clique size exactly r), not the problem of comparing two unknown optimum clique values. In the target class a is computed by sorting degrees; the existence of a g-witness at or below a+1 is an NP condition, and equality is that NP condition intersected with the complement of the analogous NP condition g≤a. Connectivity, bipartition, radius at most four, 2-degeneracy, and, if desired, membership in the explicit padded profile family are all testable in polynomial time (the profile family can be matched to graph order). The finite reduction therefore yields NP-completeness of the first test and DP-completeness of equality on the stated class under standard polynomial many-one reductions, as paper corollaries rather than kernel machine-model statements. These are lower bounds on recognition under conventional complexity assumptions, not impossibility of any structural characterization. A bounded exact-phrase search located related domination complexity and the known source problems, not another matching pair of recognition/profile theorems; it cannot establish priority.

## Independent finite falsification attempts

An independent script creates actual adjacency lists and computes a by sorted degree prefix. To obtain the optimum g it first fixes only vertices of degree less than two, enumerates the selected hub/real-point separator assignments, and **optimizes each residual component by all possible masks**, using the real adjacency constraints. It never uses either transferred formula to obtain g, nor uses a worker script to generate an expected degree multiset. The oracle separately enumerates maximum cliques and minimum hitting sets. It checks actual connectivity, bipartition, reach bound, peeling degeneracy, exact vertex/edge counts, matching profile, transfer formulas and threshold directions. It covered 177 complete graph optimization instances, including 82 clique-encoding instances (of which 41 were fixed-threshold padded instances), with exhaustive labelled source graphs of orders 0 through 3, repeated/empty/rank-three-plus incidence cases, and a 257-bit out-of-range threshold handled without building the large graph. The two rank-three-or-higher examples with repeated lines deliberately failed the degeneracy check as predicted, without failing the general hitting-set results.

At source n=3 and r=2, the empty graph, P3 on labels 0–1 and 0–2, and K3 have omega of 1, 2 and 3. Their 441-vertex outputs have the same degree multiset 1^204, 3^229, 4^2, 9^3, 13^2, 68^1 and the same a=306, while g is respectively 308, 307 and 306. Thus the first fails g≤a+1, the second attains equality, and the third satisfies strict inequality. These are executable illustrations, not new formal theorem targets.

## Reproducing

Use the exact project tree with the committed pinned Lean and mathlib. In a separate checkout, run `lake build Challenge Solution Axioms` and `lake env leanchecker -v --fresh Solution`; the repository's proof scripts of this freeze can create exact exports in an empty local directory for direct checking. The stock isolated `lake comparator --config comparator.json` is separate and needs a supported host sandbox. This mathematical freeze does not yet contain final Palomar intake metadata.

## Exact independently executed verification

The older freeze `64bf7aa8c49480198d8008f87da568b6f0cdc4ba` directly checked in the proof kernels but failed strict export alignment: high-constructor derived DecidableEq carried a module-hygienic match helper, and the symmetry proof had four module-private simplifier helpers. The repair raises the deriving threshold to 100 for the old constructor-matching algorithm and replaces just three `simp only` invocations in the symmetry proof by explicit `rw`. Only Challenge and HDomain change; all six statement texts are byte-identical, as are the other 15 modules and checked configuration. The adjacency function, instance signatures and statements are unchanged. The new exact byte-prefix check, fresh build, positive Comparator static check and independent statement-closure scan identify the checked result, not the old export. The repair patch records the exact change; it is not proof of a new result.

| Check | Exit | Observed result |
|---|---:|---|
| Exact clean Git extraction, 17 strict modules | 0 | Project artifacts rebuilt in an empty output directory, automatic implicits disabled and warning-as-error on the proof side. Six intentional holes remain only in Challenge. |
| Full fresh transitive Lean kernel replay | 0 | `leanchecker -v --fresh Solution` with pinned transitive dependencies. |
| Source and axioms | 0 | Six normalized Challenge and Solution statements same as archived older bytes, including from_clique's let. Independently checked HDomain exact byte prefix, four pinned Formal Conjectures definitions, and 63 exact named probes under the standard three-axiom whitelist. |
| Direct default Lean kernel, NanoDa, verified con-ron | 0 / 0 / 0 | Three direct checks on the same independently rebuilt Solution export. |
| Static Lake.Comparator | 0 | Actual `Lake.Check.compareAt` and `Lake.Check.checkAxioms` pass for all six targets. Independent complete statement-closure check has zero mismatches. |
| Independent graph tests | 0 | 177 exact graph optima plus source/geometry/profile and binary clipping checks. |

Stock isolated export-mode comparator exit 1: this host blocked Bubblewrap NETLINK_ROUTE before its isolated checker/build. The direct and static successes above are separate, not an official isolated/hosted pass.

Stock isolated source-mode comparator exit 1: Bubblewrap failed to set up its private home mount on this read-only host before dependency resolution and proof checking. No hosted claim.

Exact Git project tree: `0368f95ca8e3702194a913e864138122f189f990`. Lean `v4.35.0-rc2` (`11acb17ec6b07a8f9e9173e6845197929540936b`) and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; all inherited dependency repos matched the committed manifest.

Selected output checks:

```text
Fresh transitive Lean kernel replay:
replaying Solution with --fresh
Kernel fresh exit=0
2026-12-13T16:27:30Z
con-ron: accepted 7827 declarations (--verified)
examined 6791 constants
PASS Lake.Check.compareAt: exported theorem targets and transitive statement constants.
PASS Lake.Check.checkAxioms: exported proof dependencies under the configured whitelist.
```

SHA256 for independent exports and raw receipts:

```text
f0659557658c728b0b979c95fa76e7abcac1a36f1aae451b6ffc624061cb5854  Challenge.ndjson
491f6e606234091e7b17b9172b02e7cec7b9d649f4bf7db594249b814949edf9  Solution.ndjson
9a742c42f00f4a3ac99773e25e4b804bcbe15b6216eb15072c2781f1f3fdef85  rebuild.log
a07d040ae1beabfabeac3500bc962806d5e798b26902ae6ae5fdb96a7d180f21  semantics.log
3495cc8f72bdf3fb036986d52351fc42ea85908abcc83607d3f24984d96a89df  graph-audit.log
e5070d189811f1c10110388e04a2a94cd317b261d1fc7b90800d8b15effd2559  static-comparator-core.log
64c7de205130399468b49deee1931f5656e1d9f77fc02a327e634eae7846264c  direct-lean-export.log
e61a9723e3047919a1e3a7d68cd4c9cac88a4c83f6fe3962be171a08d65d8c5d  direct-nanoda.log
27f1e0e4faa0cb4a23f82b29210ee31530e01e5a2c623826edd8b6fc94897a08  direct-con-ron.log
9f1f7d468abfe12f42aa43cadd754a894179a1491a862d8f8d3bd47ec009dc3e  official-export-comparator.log
495946d983f41e7ac8a42ab3872a7263353d00e4308b4a712367878e28e89ea3  official-source-comparator.log
2ad7e1e4aecf006ed787f8b75c62c95fc71713c07c1ce64bb3111533a6585c5f  closure-diff.log
6aa3001571752525373ef1a7512ebbf0c3dc50420049f46e192ddb1fe551dd86  repair-diff.patch
```

SHA256SUMS covers the evidence and scripts. No push, registration, submission or external edit was performed.
