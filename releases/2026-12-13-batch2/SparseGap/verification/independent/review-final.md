# Independent review: SparseGap (degree 1/3, high girth)

Exact mathematical freeze `904bb9f627bdfdce2906a7ad8490d17427e92dc6`, `work/2026-12-13/projects/SparseGap`, project tree `e11e9abeb29f6805abee92173373a71fe4571f36`. Independent automated review on 13 December 2026 UTC. This is not an official Palomar verdict, human peer review or absolute priority claim. No new work beyond this immutable construction is included.

## What the checked statements say

Here g is **ordinary** 2-domination: only vertices outside the chosen set require two selected neighbors. The annihilation number a uses degree multiplicities and the edge count as budget. The four invariant/degree declarations match [the pinned Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph). This construction is a different computational barrier for the general questions of [Yue et al. §5](https://arxiv.org/pdf/1904.12141#page=13), not a solution to their general structural classification and not about total domination.

A Board has n≥1 source vertices (a chosen `Fin n` root witnesses nonemptiness), m indexed oriented edge records without loops, positive stride R, and t≥0 rings. Repetitions of an unordered source edge are permitted; m counts records while the underlying simple source graph forgets duplicates. Let K=Rm, L=6K+2, H=6R+4, N=nL+tH, M=n(6K+1)+m+t(H+1), and D_0=n(4K+1)+t(4R+2). The name alpha is the maximum cardinality of a set containing no pair of endpoints of a source record; since the underlying source relation symmetrizes precisely those records this is its ordinary independence number, independent of orientation and multiplicity.

| Exported name | Independent semantic alignment |
|---|---|
| `capacity` | The core really has N vertices, M edges, maximum degree at most 3, and dissociation optimum D_0+alpha (induced maximum degree at most 1). |
| `transfer` | After completion with leaves, g+(D_0+alpha)=ell+N and a=ell+floor(M/3); also 3N+m=3D_0+M+2n+t, without a divisibility assumption. |
| `recognition` | With 2n+t=3k+m+3, g+alpha=a+1+k, g≤a+1 iff k≤alpha, and g=a+1 iff k=alpha. |
| `shape` | Output bipartite of degrees in {1,3}; **connected if the source is connected**. The number of private leaves is ell=3N−2M and the number of output edges is ell+M. |
| `common_profile` | The **multiset** of degrees is the same for Boards with equal n,m,R,t, even with different orientations, source incidences or chosen roots. This does not assert the output graphs are isomorphic. |
| `girth` | Every nonempty induced vertex set with two **distinct** internal neighbors at each vertex has at least 6R−2 vertices. A cycle's vertex set has this property even if there are chords. This gives a girth lower bound, not an exact girth or a claim that a cycle exists. |

Degree bound and high girth can be required together in the same generated graph. Planarity, the clipping and input padding reductions, and NP/DP membership/hardness are ordinary paper corollaries, **not Lean machine-model, embedding or complexity theorems** in this package.

## Arithmetic and combinatorial stress review

**Port indices and geometric validity.** Every original row is the path on positions 0,…,6K+1. Record j with endpoints u,v uses position 6Rj+4 on u and 6Rj+1 on v. Both lie at positions 1 modulo 3 and have different parity. They are individually internal (strictly between endpoints) and no port is reused, because they lie in disjoint intervals [6Rj+1,6Rj+4] and the two occurrences for the same record are on distinct rows. Repeating a source record at a new index leaves alpha unchanged but creates distinct physical ports and edges. Internal edges remain within a row or ring; links join distinct blocks, so no duplication or loops are hidden by symmetrization. As extra ring edges, connect root position 0 to ring zero at position 3, then each ring's position 0 to the next ring's position 3. The chain links are bridges, and each port has only one external link. Every edge switches parity, including the cyclic wrap since H is even. Contracting each row and ring gives the simple source connectivity relation plus the ring chain at its chosen root. Private leaves do not affect interblock connectivity. Isolated sources or the zero-ring case are allowed, without a false unconditional connectedness assertion.

**The common downward word direction.** On paths, any chosen triple of consecutive core vertices gives induced degree two to its middle vertex, so dissociation forbids it. Split around each pair (3i,3i+1): both sides partition into triples. A full row of cardinality 4K+2 therefore contains both vertices of **every** such pair, including its two endpoint pairs. Thus every native port of a full row is selected and already internally adjacent to one selected vertex. Another full row across a native link would make this degree two. Full rows correspond to an independent set, so the overall contribution from paths is at most n(4K+1)+alpha. This works for both outgoing and incoming endpoints using a single fixed word direction; no local reversals depend on the edge orientation. The high word (110) repeated 2K times followed by 11 attains 4K+2. The low word (101) repeated 2K times followed by 10 attains 4K+1 and omits **both** native port types because each is 1 mod 3. For rings, a linear scan could give 4R+3, but equality forces the first/last ring vertices selected, since deleting either leaves a multiple of three. The second and penultimate must then be omitted, and the middle 6R contributes at most 4R. The ring word (011) repeated 2R+1 times followed by 0 attains 4R+2; positions 0 and 3, and the final position, are omitted. Both kinds of ring bridges are therefore harmless. These words around an independent set of full paths attain the upper bounds simultaneously, also when K=0 and a row has just two vertices.

**Leaves, score and calibration.** Adding 3−deg_J(v) private leaves makes every original core vertex degree 3, so its omission from a 2-dominating set is feasible iff at most one core neighbor is also omitted. All leaves are forced. The count ell is 3N−2M by handshaking, and edge budget is ell+M; after consuming the ell degree-one entries the sorted remaining prefix has exactly floor(M/3) degree-three entries. There are enough of them, since M≤3N/2. This proves the transfer formulas even when M is not a multiple of 3. Under 2n+t=3k+m+3 the count identity implies M=3(N−D_0−k−1) in integer arithmetic, so the claimed recognition equality follows without rounding or truncation. Degree multiset equality is exact, determined by n,m,R,t via N and ell, not the particular incidences or root.

**The actual girth argument.** A leaf cannot belong to a set in which each vertex has two distinct internal neighbors, so discard the completion fringe. Without rings, choose a nonempty maximal selected row interval. Its two endpoints need external selected neighbors, as a vertex has at most one external link and the interval must have at least two vertices. Their native ports lie on the same row but belong to different records. The nearest two candidate positions in consecutive record slots are spaced by 6R−3; the selected interval therefore has at least 6R−2 vertices, inclusive. With rings present, consider the greatest indexed ring touched by the set. It has no selected successor ring, so its only possible selected external neighbor is at position 3. A proper nonempty selected subset of that ring would have an internal run requiring two distinct external ports; a singleton run has too few neighbors as well. Thus that greatest ring contributes its entire H=6R+4 vertices. The Lean proof certifies the size bound directly by the corresponding maximal/minimal run lemmas. These arguments concern every nonempty induced set with the stated degree condition; there is no formal claim that the lower bound is always attained.

## Traditional complexity deductions (not exported as Lean complexity theorems)

**Clipping.** Mathematical Board recognition only uses the calibrated natural t=3k+m+3−2n. Before constructing a large output, reject k>n with a fixed valid no/no construction for the two tests (e.g. source K2 and k=2, at the chosen fixed stride). Handle the empty input graph separately; a one-vertex source with k=1 gives a yes/yes example. If the intended calibrated t is nonpositive, a uniformly random ordering of the underlying source graph selects an independent set by retaining each vertex that precedes all its neighbors. Its expected size is the sum of 1/(d+1), which is at least the sum of (4−d)/6 since (d−1)(d−2)≥0 for nonnegative integer d. The mean is therefore at least (2n−m)/3, also when m counts duplicated edges because then 2m is an upper bound on the sum of simple source degrees. Nonpositive t implies alpha≥k+1. The fixed star K1,3 (g=a=3) thus gives **yes to the inequality but no to equality**, and is acyclic. This fallback preserves answers, not the affine identity. No oversized binary parameter is uncritically expanded; a fixed target girth b uses a fixed R with 6R−2≥b, for which the construction is polynomial in standard explicit graph encoding. A parameter b arbitrarily large in binary is not the hardness statement proved by this argument.

**Connected source and uniform profiles.** For nonempty CLIQUE/EXACT CLIQUE source J, complement and add one new vertex adjacent to all existing vertices to connect it. The independence number is still omega(J), since an independent set using that new vertex has size only one. If the hard family should also have a uniform degree profile at fixed input order, pad the list of source edges by repeating a real edge (the universal connector supplies one), e.g. to m=binom(n,2)+2n for the Board source order n. This forces t>0 for valid thresholds and does not change alpha. At fixed n,k,R the new profile is fixed. To make the threshold fixed by **original** order alone as well, first pad a nonempty CLIQUE graph on p vertices at threshold r≤p by joining p−r universal vertices to the old graph and each other, then adjoining r completely isolated vertices. This has order 2p and clique number omega+p−r, to compare to p; complement/connection/list padding then set both Board n and k, and hence m,t, by p alone. This is a paper construction, not a combined planar restriction: the universal connector and edge-list repeat padding are not assumed to preserve the separate planar source condition.

**Planar embedding.** A planar source with at most three incident edge records at each vertex can be expanded inside disjoint vertex disks. Use a path with its external ports along one side. A cyclic order on at most three labels is a rotation of the sorted path-port order or its reversal, so reflect the local drawing if needed, keeping the mathematics' common indexing direction unchanged. Original edges route through their existing strips. Private leaves lie locally and the ring chain can be inserted in a face at the root endpoint. For the planar **threshold** reduction, start from [Garey and Johnson 1977, Lemma 1](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/JohnsonDavid1.pdf#page=2), planar vertex cover of maximum degree three, and take the complementary independent-set objective (not the complement graph). If the source is disconnected, subdivide an outer edge of each nonsingleton component by four new vertices: doing two successive two-subdivisions increases alpha by exactly two. For a two-subdivision uv replaced by u-a-b-v, an old independent set always extends by one new vertex; conversely an independent set of the new graph using both old endpoints uses neither a nor b and can drop one endpoint, and one not using both includes at most one new vertex. To connect components with no further dependence on a witness, attach up to two separately added x-a-b paths at distinct subdivision interiors (an isolated singleton can host two), and join successive components by a-a edges between free pair stubs. Each added pair contributes exactly one to alpha: at most one as an adjacent pair, and choosing all b's adds one each regardless of the old optimum and added bridges. All degree and planar conditions persist; place each chosen edge on an outer face and chain the components outside their disks. These arguments establish the planar threshold corollary, not planar equality DP-hardness.

**Membership and provenance.** Karp's [original CLIQUE NP-completeness](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) and Papadimitriou–Yannakakis [1984 §2 Theorem 1](https://doi.org/10.1016/0022-0000(84)90068-0) for largest clique size exactly the supplied threshold yield NP-hardness/DP-hardness for the respective tests on connected bipartite degree-1/3 graphs of any fixed required girth. Sorting degrees computes a; guessing a set verifies g≤a+1 in NP. Equality is that NP condition intersected with the complement of the NP condition g≤a, giving DP membership. The graph restrictions are polynomial-time checkable. For the planar threshold source, the degree-three result is Garey–Johnson (1977), not the planar-degree-six bound immediately supplied by Garey–Johnson–Stockmeyer (1976). A bounded search did not establish exhaustive priority; existing separate domination NP-hardness results do not automatically settle comparison with annihilation.

## Independent finite falsification

- Reconstructed vertices/edges directly, explicitly checked no loops or duplicate output edges, and optimized the induced-degree-one problem by an independent automaton enumerating binary assignments to both ends of every native link. Pair choices impose whether the internal predecessor/successor can be selected, and residual row and ring optima are computed by exhaustive finite-state dynamic programming with wrap checks. The ring chain uses a separate two-port transfer. This optimizer does not use the high/low word formula or the theorem's optimum. Independent BFS checks connectivity, bipartition and shortest cyclic length; sorting the actual degree list checks annihilation.
- The exact oracle checks 56 complete boards, including 30 with repeated unordered records, 20 using the arithmetic calibration and seven acyclic outputs. Both orientations and disconnected boards are exercised. There were 1,461 nonpositive-t cases checked by exhaustive source independence up to order 5. Same-profile boards at n=4,m=6,R=2,t=7,k=2 have 390 degree-one and 408 degree-three vertices, measured girth 16, and a=529. The sources are K4, a doubled P4 edge list, and a doubled three-leaf-star edge list. Their alpha values 1, 2, 3 give g=531, 530, 529. The threshold respectively fails, holds at equality, or holds strictly. These are examples, not a general exact girth claim.
- The separate paper-only diagnostic checks actual final degree multisets for 40 original CLIQUE relation/threshold pairs after the size-only padding, and exact independence offsets for five component-joining fixtures. Ten expanded outputs come with explicit planar rotation systems: the face permutation gives Euler characteristic 2 on each connected graph (largest order 11,794). This supplements the planar reasoning; it is not a Lean planarity certificate or a planar equality hardness result.

## Reproducing

Use the exact project tree and committed Lean/mathlib pins. In an isolated checkout, `lake build Challenge Solution Axioms` and `lake env leanchecker -v --fresh Solution` verify the compiled proof. The portable report has checksums for the exact freshly reconstructed proof exports and audit evidence. A supported bubblewrap host is still required for the stock isolated `lake comparator --config comparator.json` workflow; direct checks on this host do not substitute for official submission. The mathematical freeze itself does not carry final Palomar intake metadata.

## Exact independently executed verification

| Check | Exit | Observed result |
|---|---:|---|
| Clean exact extraction and strict rebuild | 0 | All 21 exact modules rebuilt from source in an empty artifact directory; implicit settings disabled and warnings-as-errors except six deliberate Challenge holes. Challenge is 238 lines and 8,405 bytes. |
| Complete transitive fresh Lean kernel replay | 0 | Actual `leanchecker -v --fresh Solution` from exact new project artifacts and pinned dependencies. |
| Source, header and axioms alignment | 0 | All six exact normalized theorem headers, exact 191-line SDomain byte prefix in Challenge, and four Formal Conjectures definitions. Exactly 116 independent named queries: 92 use all 3 standard axioms, 21 use two, two use one, and `SG.lift_reach` uses none. |
| Direct Lean, NanoDa, verified con-ron | 0 / 0 / 0 | Same exact independently rebuilt Solution export. |
| Static Lake Comparator library | 0 | Actual compareAt/checkAxioms passed on all six targets, and independent union-of-statement-closures comparison saw no mismatches among 6,551 constants. |
| Stock isolated Comparator export mode | 1 | Statement matching reached the sandboxed checkers, but host Bubblewrap could not set up NETLINK_ROUTE. This is not a proof rejection or a hosted pass. |
| Stock isolated Comparator source mode | 1 | This host's read-only private root-home mount blocked Bubblewrap before dependency resolution/build. No hosted result. |
| Independent finite board and prose diagnostics | 0 / 0 | Exact board optima, repetition/profile/girth and separate padding and rotation-system tests passed. |

Exact Git project tree: `e11e9abeb29f6805abee92173373a71fe4571f36`. Lean `v4.35.0-rc2` (`11acb17ec6b07a8f9e9173e6845197929540936b`) and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; all inherited dependency repositories matched the commit pins.

Selected raw checks:

```text
Fresh transitive Lean kernel replay:
replaying Solution with --fresh
Kernel fresh exit=0
2026-12-13T16:46:23Z
con-ron: accepted 8023 declarations (--verified)
examined 6551 constants
PASS Lake.Check.compareAt: exported theorem targets and transitive statement constants.
PASS Lake.Check.checkAxioms: exported proof dependencies under the configured whitelist.
```

SHA256 for independent exports and raw receipts:

```text
adbdff376a59301b4dff9e557b0044506d7b997e820e499a19a1ce5b461d43a6  Challenge.ndjson
b04e4eeec98f87128d574d197dd410faf4548e2832f177704860d550e2f0caa8  Solution.ndjson
15a1fec6fe56b45e040911a72538b6f3e9d76328f6f29fb6ed96bec674b010b9  rebuild.log
e84ae1ddaa95e78ef4c28d3b10bce8729d9fb4baf28825b564724bb1a0f39e25  semantics.log
ed1e8f40581802408b586ade93f39cc9ea07b7a2dcc12b8a3403c16f1c8e2bc8  board-audit.log
9a9df4c1ae1d217dcd0fdea80ddcd371e65eb0b9eef7124353b9853de76b38c6  prose-audit.log
dd562ac41f4377eaa48232668e954d60f69536a5868654f430766423616c34f5  static-comparator-core.log
ec5b9b42488fe2ff213b0b622baa691fe7523ce89096a1244fdda6cd9665d478  direct-lean-export.log
473bc5a5d02b6c878a457e7903b5dafb80639a8071c318b3d179950605ada15f  direct-nanoda.log
4184ca7b0a3bdcd6e6df603a3dcd582b1f84a10f19a210550fafb9ca8b64e876  direct-con-ron.log
45baba0825ca83c60038392b61809c81722f36fd13e142714cc0c793f71b6257  official-export-comparator.log
b36e81fd34b46a53fb2ae02e45e6ebb978e1a7b942344a7ee22be94b823d5198  official-source-comparator.log
9199ff12f8ae7d3018f34839e822bde75ea7e83d6ce1897409486d7cab7e7b66  closure-diff.log
```

SHA256SUMS covers the evidence/scripts. No push, registration, submission or external edit was performed.
