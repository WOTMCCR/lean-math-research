# Independent review: RefineGap (anonymous multiset rounds)

Exact mathematical freeze `42ffd5d3b53c687552125dd7e76dad63c440a3c0`, `work/2026-12-13/projects/RefineGap`, tree `f3e910cd9de2607323ec936a0b80292338888daf`. Independent automated check, 13 December 2026 UTC. The scope is ordinary 2-domination, not total or double domination. This is not an external submission, hosted registry check, human review, or absolute novelty determination.

## Formal scope

Ordinary g counts the smallest set giving each **outside** vertex two chosen neighbors. Annihilation a uses the multiset of degrees, taking the largest possible size of a submultiset whose degree sum does not exceed the edge count. The underlying four graph declarations match [pinned Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph). The graph comparison questions are motivated by [Yue et al. §5](https://arxiv.org/pdf/1904.12141#page=13); this is an information/recognition barrier, not a structural classification of all the graphs asked for there.

| Exported Lean target | Actual semantic content |
|---|---|
| `coding` | Every finite source graph on n vertices, including n=0 and 1, admits a labelled incidence family that exactly reindexes the explicit pair rows. Both points and row labels are bijective. |
| `balance` | With n≥2, every such encoding has n+3n² points, n²(3n+1) rows, size two on every row, each point in exactly 2n indexed rows, and tau+omega=n+2n². |
| `shape` | Every encoded graph is connected, bipartite, 2-degenerate and centered within radius four, at any natural wrapper offset k (no n≥2 premise needed for this endpoint). |
| `recognition` | For n≥2 and 0≤r≤n, wrapper offset k=n+2n²−r gives g+omega=a+1+r, and exact comparisons g≤a+1 iff r≤omega and g=a+1 iff r=omega. |
| `indistinguishable` | With n≥2 and equal wrapper offset k, **any** two encoded sources of the same n have equal output state multisets at every round under every permitted anonymous common deterministic multiset-update rule. The internally chosen exact labels point/row may differ. |
| `interval` | Each pair of natural parameters t,k yields t+1 pairwise blind outputs (including the one-graph case t=0), with exact common order 156t+9k+24, size 180t+9k+26 and a=108t+7k+16. The g values are 111t+6k+17+i, for i in Fin(t+1), all connected, bipartite, 2-degenerate and radius≤4. |

This is not a degree-one/three high-girth result; that is a different construction. RefineGap's hub may have large degree. Do not combine this subclass with SparseGap planarity, large girth, or bounded-degree restrictions.

## The regular pair encoding

For every **ordered** (i,j), including diagonal and both orders, create a private triangle of points b,m,t and n−1 indexed copies of each triangle edge. For a distinct source nonedge add the four rows comprised of a further copy of every triangle edge and the real pair {i,j}. Otherwise add {i,b}, {j,b}, and two indexed copies of {m,t}. Each of the two real endpoint incidences contributes once per slot: if i=j then the two equal {i,b} lines remain two distinct, proper size-two row records. In either branch each private point receives exactly two more incidences. This proves frequency 2n for both real and gadget points and n²(3n+1) rows. The n≥2 condition guarantees all of the baseline triangle edges in the general argument. Do not silently erase it even if the small cases happen to satisfy some additional identities.

Any hitting set needs at least two private vertices per triangle. Its unselected old points form a clique, since they cannot be the endpoints of any listed nonedge. Conversely, select all original points outside a maximum clique plus b and either other private point in each gadget. This covers every row (including the repeated {m,t} and loops avoided by the branch condition). Hence tau=n+2n²−omega. Reindexing genuinely preserves both the multiplicities of separate rows and all cardinalities. The graph wrapper inherited from the repaired HardGap core then gives the exact ordinary comparison at offset k. All H-prefixed Lean modules are independently checked byte-for-byte against that verified mathematical core.

## The common 13-label quotient

Write b=P.n, m=P.m and T=b+2m+3 for an indexed rank-two family whose point frequency is d. The table has 13 **possible** role labels, not necessarily 13 nonempty cells or a minimal color refinement partition. The multiplicities listed in the neighbor column are per vertex.

| Label | Role | Size | Neighbor labels |
|---|---|---:|---|
| 0 | hub | 1 | 1 twice, 2 b times, 3 3k times, 8 T times |
| 1 | hub leaves | 2 | 0 |
| 2 | real point | b | 0, 4 twice, 6 d times |
| 3 | dummy point | 3k | 0, 5 twice |
| 4 | real-point leaves | 2b | 2 |
| 5 | dummy-point leaves | 6k | 3 |
| 6 | line | m | 7, 2 twice |
| 7 | line leaf | m | 6 |
| 8 | square port | T | 0, 9 twice |
| 9 | port-adjacent corner | 2T | 8, 10, 11 |
| 10 | opposite corner | T | 9 twice, 12 |
| 11 | adjacent-corner leaves | 2T | 9 |
| 12 | opposite-corner leaves | T | 10 |

This is checked directly by each graph constructor: rank two gives exactly two real neighbors at a line and the common point frequency determines the only incidence-dependent neighbor count at a real point. A repeated line creates separate line vertices, not parallel edges. Dummy points never have line incidences. The two symmetry-related corners use the same color because their neighbor role multiset is identical. The output size profile and all rows of this table depend only on b,m,T,d,k, never on incidence arrangement. Some roles are empty at k=0 or in the zero-block interval t=0; the proof supplies an arbitrary unused state for an empty role and it cannot enter any existing vertex's neighbor multiset.

At step j the state of every vertex is a common function of its role label in both graphs. This holds initially by the shared uniform state. If states have this form in one round, the previous state and the entire neighbor-state multiset agree for vertices with the same role label, so the **same** update function at that round gives the same next state. The shared cell sizes give identical *global multisets* for every j. The formal alphabet is an arbitrary type in Lean’s default universe (`X : Type`), with no finite bound on the number of colors. No claim of a universe-polymorphic Lean theorem is made. The update may use the natural round index, the previous state and the neighbor multiset, but no vertex identifiers, port orderings, side information, separate graph-dependent updates, randomness, or higher-order tuple states are being asserted. Equal state histograms do not mean a matching graph isomorphism.

## The interval, endpoints and padding

The cheap six-point block is three disjoint pairs with **two indexed copies of each pair**. It is not an ordinary six-cycle, even though a six-cycle would also have vertex cover three. The expensive block is two disjoint triangles with a row for each of their six edges. Both have six points, six rows and frequency two on every point; their exact hitting numbers are respectively 3 and 4. Taking i expensive blocks and t−i cheap blocks gives tau=3t+i with equal dimensions/frequency across the whole family. This uses disjoint blocks and preserves row multiplicities. The invariant formulas then give g-a=1+3t−k+i. In particular t=0 is a valid one-entry interval, not a separate positivity case. There are linearly many values in output order by taking k fixed (or O(t)); not a uniform lower bound proportional to output order if k may be arbitrarily larger than t. For t≥2, taking k=3t+s with 1≤s≤t−1 witnesses all three comparison dispositions **within a single class**.

Before building a CLIQUE/EXACT CLIQUE reduction, reject thresholds above the source order as a fixed no-instance for both problems rather than expanding a large binary integer; handle empty source without requiring the n≥2 formal hypothesis. For an original nonempty graph of order p, after 0≤r≤p, join p−r new clique vertices to all original vertices and each other, then append r vertices that are isolated from all vertices (including those new clique vertices). The padded order is 2p and new clique number omega+p−r; compare to r'=p. The same-order encoding at k=2p+2(2p)²−p is then independent of original r as well as original edges for purposes of message equivalence, and satisfies n=2p≥2. This describes a family of equivalence classes indexed by growing size, not hardness restricted to a single finite class across all input orders.

## Classical corollaries and priority boundary

A canonical color-refinement update can encode the old color and neighbor multiset injectively into a natural state. Conversely, for any deterministic anonymous update, equality of canonical colors at a given round forces equality of those arbitrary states, also by induction. Thus the anonymous global invariant is exactly the ordinary color-refinement (1-WL) blind relation, by classical argument; this equivalence is not a separate Lean theorem here. [Dell–Grohe–Rattan, ICALP 2018, Theorem 1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2018.40) identifies it with equal homomorphism **counts from every finite tree** (also see [Dvořák’s earlier 2010 logical result](https://doi.org/10.1002/jgt.20461) and [Kozachinskiy’s 2025 proof](https://arxiv.org/abs/2507.14669)); no claim about embeddings, induced copies, cycles, or higher-dimensional Weisfeiler–Leman follows. The forward tree-count implication is also visible directly from the quotient: for any rooted tree multiply over children the sum of their root-fringe counts across the relevant neighbors, and then sum over graph vertices. Both recursive subtree counts and root-cell multiplicities depend only on the common quotient.

[Karp's CLIQUE](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) uses existence of a clique of size at least r. [Papadimitriou–Yannakakis, 1984, Theorem 1](https://doi.org/10.1016/0022-0000(84)90068-0) supplies DP-completeness of EXACT CLIQUE for a supplied optimum size r (not comparison of two unknown optima). The exact finite transfer plus the padded graph family give classical polynomial reductions; existence of a small ordinary 2-dominating set is in NP since a is obtained by sorting, and equality is the first threshold language intersected with the complement of g≤a. These NP-/DP-completeness conclusions, the classical input encoding/padding, and the tree-count equivalence are **prose implications**, not mechanized complexity or homomorphism theorems. The graph class of interest is connected, bipartite, 2-degenerate and radius≤4, and the hard images at each padded source size share the anonymous invariant. Neither generic failure of 1-WL on some graph invariants nor the tree-count theorem itself is new; the claimed contribution is this exact ordinary domination/annihilation construction and calibrated spectrum. A bounded targeted search across both domination/annihilation and equitable-partition/Weisfeiler–Leman terms found related invariant limitations, not an identical theorem; it cannot establish priority. In particular, [Rauch–Rautenbach 2023](https://doi.org/10.1016/j.ipl.2023.106387) concerns recognizing equality with the independence number, a different graph parameter, and does not imply this result.

## Independent finite diagnostics

- Built 32 encoded and 16 interval graphs from independent adjacency construction, forced only actual degree-one vertices, and optimized the remaining true 2-domination constraints by exhaustive separator assignments and exact component mask enumeration. Ordinary annihilation was computed by sorted-degree prefix independently. The audit also enumerated the maximum source clique and solved the encoded hitting-set separator problems without either formal transfer formula. Exact order, size, neighbor sums, role counts, radius and 2-degeneracy agree.
- Across paired/family outputs, checked all local equitable cell counts and 160 jointly canonical color refinement rounds, 126 rounds of a separate 19-state noninjective deterministic neighbor-multiset rule, 136 exact rooted-tree homomorphism count comparisons, and eight explicit same-size padded quotient examples. These finite tests are not the universal proof.
- At t=2,k=7 the three outputs each have 399 vertices, 449 edges and a=281; direct masked graph optimization gives g=281,282,283. These lie strictly below, at, and strictly above a+1, respectively, despite identical role counts, tested state distributions and tested tree homomorphism counts. For t=0,k=0, the 24-vertex/26-edge single output has a=16,g=17. In the examples with k=0 the dummy roles really are absent.

## Reproducing

Use the exact project tree and pinned Lean/mathlib. A separate checkout can run `lake build Challenge Solution Axioms` and `lake env leanchecker -v --fresh Solution`. Stock `lake comparator --config comparator.json` needs a supported Bubblewrap host and is separate from the direct and static checks. The exact mathematical freeze does not itself carry final Palomar intake metadata.

## Exact independently executed verification

| Check | Exit | Observed result |
|---|---:|---|
| Clean exact extraction and strict rebuild | 0 | All 25 exact Lean modules rebuilt from source in an empty artifact directory. Implicit settings disabled; warnings-as-errors except deliberate Challenge holes. |
| Complete transitive fresh Lean kernel replay | 0 | Actual `leanchecker -v --fresh Solution` from newly rebuilt exact project artifacts and pinned dependencies. |
| Source, header and axioms alignment | 0 | All six normalized theorem headers, direct raw comparison of HDomain and WG declaration bodies across both source namespaces, and four definitions against pinned Formal Conjectures. Exactly 94 named actual responses: 90 use all three standard axioms, four only one. |
| Direct Lean, NanoDa, verified con-ron | 0 / 0 / 0 | Three replays of the same independently generated exact Solution export. |
| Static pinned Lake Comparator library | 0 | Actual compareAt/checkAxioms passed on all six targets; independent closure traversal found no mismatches among 6,776 reachable statement constants. |
| Stock isolated Comparator in export mode | 1 | Statement matching reached the checker dispatch; this host's Bubblewrap could not set up NETLINK_ROUTE. Not a proof rejection or a hosted pass. |
| Stock isolated Comparator in source mode | 1 | This host's read-only private root-home mount blocked Bubblewrap before dependency resolution/build. No hosted result. |
| Independent finite adversarial diagnostics | 0 | Actual graph optima, full cell table, anonymous message recursion, rooted tree counts and common profile samples passed. |

Exact Git project tree: `f3e910cd9de2607323ec936a0b80292338888daf`. Lean `v4.35.0-rc2` (`11acb17ec6b07a8f9e9173e6845197929540936b`), Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; inherited dependency repos are clean and match the commit pins.

Selected raw checks:

```text
Fresh transitive Lean kernel replay:
replaying Solution with --fresh
Kernel fresh exit=0
2026-12-13T17:09:45Z
con-ron: accepted 8093 declarations (--verified)
examined 6776 constants
PASS Lake.Check.compareAt: exported theorem targets and transitive statement constants.
PASS Lake.Check.checkAxioms: exported proof dependencies under the configured whitelist.
```

SHA256 for independent exports and raw receipts:

```text
c508487ec5e76558d45e154f2f7d644cf8bc75f610536d0ece366558adbe1fdd  Challenge.ndjson
f6bd3ebeecbe47988b407c1ddaa3d3a0d003371a88fb54f3361118a33cf530c3  Solution.ndjson
8a9009670afb9f1c4e8c0ce9c12d7621d4090deda9593885cccde26e04c13ae0  rebuild.log
3ad66016d98f81924bdb79fdfeb189b60b9ccd0488b8d45411073f6511c88abb  semantics.log
da6fd44a1475c44f9759461e40967c7f990bf8dd0461c482114970f4116b0b30  refine-audit.log
835075a236841f085c29542171ac4090375367a1b9aa486002e585b09603d166  static-comparator-core.log
b386e91bebc8fa414951e177a94b88e9c23e44bd8e56b0d15995ae1a65b9ad28  direct-lean-export.log
63e32a47b6d093aeeba5a243a04cb186a2db623aca07f2dc14a2f676d0fdbba5  direct-nanoda.log
9fbd5003312bb400f63aabc1c56febf9f7c900039412a1454fc9967c313942dd  direct-con-ron.log
6909d3124cbac7365a02b1f03cdc0412b805cf4daf8fd4f04d1ecc3ab8be0484  official-export-comparator.log
faf6ab62c2a3ea0cd4eaf2759afa075d0acbdc85929ce4b9317ad671a2d145cf  official-source-comparator.log
77835885442833209b8c2436da9c1a2c227fdd76bc44c6c889eb238ce07c7784  closure-diff.log
```

SHA256SUMS covers the evidence and scripts. No push, registration, submission or external edit was performed.
