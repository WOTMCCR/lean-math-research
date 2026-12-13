# Independent review: CactusGap (ordinary 2-domination)

Frozen mathematical core: `0d94be96f5c7cb42ac8086f2ca09ad10cd70828b`, project `work/2026-12-13/projects/CactusGap`. Reviewed independently of the proof author on 13 December 2026 UTC. Proof-side source was freshly extracted from this Git object; no project build artifact was reused. Approved pinned dependency caches were shared read-only. This is a private evidence receipt, not a registration, independent human peer review or priority determination.

## Source, claims and boundaries

Jun Yue, Shizhen Zhang, Yiping Zhu, Sandi Klavžar and Yongtang Shi, [Discrete Mathematics 343 (2020), 111707](https://doi.org/10.1016/j.disc.2019.111707), [arXiv v1 §5](https://arxiv.org/html/1904.12141v1#S5), ask in 5.1 for the connected cacti satisfying the proposed bound and in 5.3 first for cactus equality, then the general-graph equality question. Those bound/equality questions inherit at least two vertices from their Conjecture 1.1; the seven audit targets cover those **cactus** questions, not 5.2 or the second, unrestricted part of 5.3.

The paper and both Lean sides use the ordinary domination condition: only vertices **outside** the selected set need two neighbors in it. Total domination and double/total 2-domination have different conditions. The standard four definitions (domination predicate and number, multiset of degrees, annihilation number) match [Formal Conjectures at a fixed revision](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph). The degree multiset preserves multiplicity; its largest affordable submultiset is exactly the length of the sorted least-degree prefix affordable by the edge count. A `Ring` lists every cycle vertex once, has at least three vertices and requires consecutive edges, not chordlessness by definition. `EdgeCactus` compares actual unordered edge membership, so rotation/reversal is not a second cycle and any chord would violate the cactus condition. Connected simple trees, bare cycles, cacti with bridges or with several cycles at a shared cut vertex, and the two-vertex tree are all included. The separate reduction/score endpoints allow a one-vertex connected cactus.

| Exported name | Exact role |
|---|---|
| `reduce` | Some finite legal local reduction reaches a singleton from the all-two state. |
| `class_51` | For **any** completed reduction, gamma2 ≤ a+1 iff z ≤ L(3)+2. |
| `class_53` | Equality gamma2 = a+1 iff the first test passes and either L(3) ≤ z or an integer cap 2 ≤ d ≤ n other than 3 has L(d)=0. The disjunction is needed: on the four-vertex path, (g,a,z,L(2),L(3))=(3,2,0,0,1), so only the off-cap-three alternative certifies equality. |
| `score` | Exact capped-degree identity holds for every integer d≥2 and every complete reduction. |
| `excess` | On failure (L(3)+3 ≤ z), gamma2 = a+1+floor((z−L(3))/3). Natural subtraction appears only under this hypothesis. |
| `rare_bound` | Every connected cactus of order at least 2 satisfies gamma2 ≤ a+1+floor(c/3), where c counts the qualifying distinct original cycle vertex sets defined below. |
| `rare_sharp` | For every c≥0, there is a connected simple cactus on 6c+2 vertices and 7c+1 edges with precisely c qualifying cycles and equality in the last bound. No uniqueness/classification of extremizers is claimed. |

## Mathematical stress review

**Reduction schedules.** In `XSep`, deleting a cycle's edges must separate its distinct vertices; a chord or an off-cycle detour would otherwise close a second cycle sharing an edge. The separation label of each graph vertex is the component attached to its unique cycle vertex. In a nontrivial current induced connected graph (`XLeaf`), reserve any putative final vertex. If there is a cycle and a nontrivial label fiber not containing the reserved vertex, recurse into that fiber while reserving its attachment; if there is no such fiber, rotate the cycle toward the reserved vertex's label and remove its other vertices. If the graph is acyclic, use a leaf different from the reserved vertex; a maximal proper connected subset containing the reserved vertex plus an outside vertex with two distinct neighbors back would produce a cycle. `XBlock` shows every geometrically legal move preserves connectivity, is strictly smaller, and leaves a root. Thus arbitrary existing legal choices can be continued. It is not a single special order.

**Shared-root boundary.** A letter is either locked, owes two, owes one, or owes zero neighbors if omitted. For each nonempty path, the 9 boundary values are maximum omission counts with exterior neighbor retained, exterior neighbor absent, or exterior neighbor absent *and endpoint required retained* on each side. The latter does not retain an extra exterior neighbor. The table uses differences from lit/lit and a flag for all-one paths' length modulo 3, with sentinel 3 otherwise. The baseline increase under appending one letter is at most one. In a ring the two path sides meet the SAME retained/omitted root; the two endpoints are DISTINCT because a ring has length at least 3, so they can supply two separate neighbors when that root is omitted. The singleton-word recurrence is not a ring with two incidences at its one endpoint. If dark/dark loses at least one baseline omission, keeping the root sacrifices at most one omission globally and regains at least one within the path; otherwise a branch can use its full omission baseline and supply 0/1/2 neighbors, measured by which endpoint-forcing tests preserve that baseline. Likewise if an individual realization attaining fewer branch omissions could do better via an omitted root, retain that root, make the branch attain the larger baseline, and the other retained-neighbor constraints only become easier. The leaf rule is the one-end case. This is why the net loss in the graph's optimum is exactly the emitted ticks rather than merely an inequality. The public `Paint` rules do not optimize gamma2 or a: they use a fixed state table, deterministic arithmetic and any legal block choices. The proof witnesses the existential branch optimum; it does not claim a benchmarked compiled graph recognizer or minimality of the automaton under all output quotient notions.

**Caps and strict thresholds.** For d≥2 set P_d = sum_v min(d,deg(v)) − m − d(n−gamma2), in signed arithmetic. At a root of current degree t the charges are 1, min(t,d), min(t+1,d), d in letter order. Root-argument losses are bounded above by d−1 on force, and b−j for signal j with b removed incidences. For the ring path the extra per vertex above one is 0, 1, min(2,d−1), d−1. The verified finite inequalities cover bases d=2,3,4 and the extension slope p−#free; this is ≥0, and ≥1 in the force case where the target grows with d. Thus local cap losses are nonnegative before taking natural subtraction. At the singleton the loss is one for debt two or free, zero for locked or debt one; only free permits one omission. The telescoping identity gives
`P_d = 1 + [d=3] z − L(d)`.
All terms except L are graph invariants for d≠3; for d=3 the *signed* z−L(3), not z or L(3) separately, is invariant. Independently, a four-cycle 0–1–2–3–0 with a leaf at 1, 2 and 3 has the two achievable score tuples (z,L(2),L(3),L(4),q) = (0,1,0,2,2) and (1,1,1,2,2): after deleting the leaves, retaining root 0 produces the second tuple. Their predicates are identical.

For a sorted degree list the least sum of k degrees is the maximum over caps of sum_v min(d,deg(v))−d(n−k), by using cap equal to the kth degree and the inequality in the other direction for every cap. For n≥3, some vertex of a connected graph can be omitted (it has at least two neighbors), so cap 1 cannot give positive P_1; at K2 cap 2 gives the needed strict witness. The more general proved query `a+s<gamma2` for integer s≥0 therefore asks L(3)+3s≤z, except that for s=0 a zero loss at a different cap 2..n also suffices. Caps after maximum degree cannot produce a new witness. This re-derives both tests and the floor in the strict-excess formula. In particular `L(3)+3≤z` cannot be silently replaced by a condition on z alone.

**Geometric rare count and sharpness.** The flag is hot exactly when all deleted ring vertices owe one and their number is 0 mod 3. Each such vertex must earlier have lost a neighbor, since initial ink is two and surviving ink can change only at a receiving vertex. It now lies on the intact ring with two different residual neighbors, so its original degree was at least three. The only possible degree-two vertex is the root. Qualifying cycles are counted by distinct vertex sets; in a cactus cycles have no chord and so do not have multiple different edge sets on the same vertex set. Once its path is removed, the same full cycle can never be counted again. The weight bound therefore uses (z≤c), not (z=c). The sharp witness is a chain of c vertex-disjoint squares: opposite square vertices connect to the chain immediately before/after, while the other opposite pair each has a leaf; the ends have one extra leaf each. Every non-square edge is a bridge, and all square vertices have degree three. For c≥1, each of the 2c+2 leaves is forced and at least two vertices per square are necessary (if only one is retained, its opposite lacks two retained neighbors). Retaining the connecting pair in every square suffices, giving gamma2=4c+2. The degree multiset is (2c+2) ones and 4c threes, giving a=floor((11c+5)/3); their difference is 1+floor(c/3). At c=0 the construction is K2 with (n,m,gamma2,a)=(2,1,2,1), also fitting the formulas.

## Prior work and significance

The exact issue is distinct from [Bujtás–Jakovac on total domination of cacti and block graphs](https://omr.fnm.um.si/wp-content/uploads/2018/03/TD-Annihilation-Cactus-Block-6.pdf). [Desormeaux–Henning–Rall–Yeo](https://doi.org/10.1016/j.disc.2013.11.020) gave the tree bound and equality class, [Jakovac](https://doi.org/10.1016/j.dam.2019.01.020) handled block graphs and bipartite cacti without bridges, and [Hua](https://doi.org/10.2298/FIL2402637H) handled all unicyclic graphs. Yue et al. §2 already constructed the star-of-cycles family with c qualifying cycles and gamma2−a=ceil(c/3) for c≥4. That achieves this new universal upper bound when c is not divisible by 3, and is one below it when 3 divides c; neither unboundedness nor slope 1/3 is claimed new. Generic tree-decomposable optimization predates this (e.g. [Courcelle–Mosbah](https://doi.org/10.1016/0304-3975(93)90064-Z)); being algorithmically computable on a cactus alone says little about novelty. The distinctive claims are a nonnegative local charge rule and two arbitrary-order necessary-and-sufficient tests, the exact failure gap, and a sharp *intrinsic* rare-cycle upper bound with all counts realized. A targeted search returned no matching theorem, not proof of absence or priority. This is a recognizer/recursive characterization, not a static listing of isomorphism classes.

## Independent executable falsification attempts

- Generated 30 distinct reachable 9-deficit-plus-flag states without copying the Lean generator, compared all 120 transitions and 480 base potential inequalities (including the independently derived least costs over the weighted reachable-state graph). Cross-checked path maxima by brute-force subsets for 5,460 words of lengths 1–6, 87,296 shared-root boundary cases, 763,840 cycle-charge cases, and 66,528 leaf-charge cases. This is in addition to kernel `decide +kernel` proof, not a replacement.
- Ran all 995 connected unlabelled graph atlas entries of orders 2–7 through two independent cycle routines (cycle DFS and block decomposition); 102 cacti passed both. Exhaustively replayed 8,367 structural schedules over 2,040 memoized graph/ink states and 103 terminal scores (distinct within each cactus), comparing both ring orientations. One atlas graph had different raw hot counts under different orders; re-running it explicitly made 8,403 exhaustive schedules in total. Independent exhaustive vertex-subset optimization and degree-prefix arithmetic agreed with every atlas output. Separately ran 306 larger schedules including 8 each for every sharp square-chain count 0 through 20, plus bare cycles and two squares sharing a cut root. These checks are finite; the universal assertions are those proved in Lean.
- Supplementary seeded multiblock/near-extremal census: 290 connected cacti (240 random block trees, two sharp chains, 48 one-leaf mutations), with 911 total intact cycles and maximum tested order 26. Brute-force independent domination optima and sorted-degree annihilation checks agreed on 1,114 additional schedules. Fifty graphs had at least three qualifying cycles; twenty had gap strictly greater than one, including eighteen mutated chains. The rare-cycle threshold alone is thus not a classifier. All exact excess predictions passed.

- For the prose example later added in documentation commit `ecafcb24311b364c701f080c8ab2be94c9d0c1ca` (proof sources unchanged), independently reconstructed both graphs from the described edge switch. Both have n=23, m=25, three qualifying squares and degree histogram \(1^9,2^1,3^{13}\), but brute optima gave (gamma2,a,net score) = (16,14,3) and (15,14,0), respectively. Seventy-two additional sampled schedules agreed. These are independently checked numerical illustrations, not separate formal theorem targets.

## Reproducing on another machine

Extract the exact Git project tree, keep the committed Lean toolchain and Lake manifest, and use an isolated checkout. A host with the pinned Lean build and matching dependencies can run the ordinary proof-side checks with:

```sh
lake build Challenge Solution Axioms
lake env leanchecker -v --fresh Solution
```

The project's offline `scripts/replay.py --fresh` also builds in an empty artifact directory and runs direct proof export checkers when invoked through `lake env`. Run the stock isolated Comparator separately, using `lake comparator --config comparator.json` on a host that actually supports the tool's bubblewrap sandbox. Do not replace a failed isolated attempt with a no-sandbox run and describe it as an official pass. Registry metadata (`formalization.yaml`) are a separate packaging step and are not present in this mathematical freeze. The checksums in this receipt identify exactly the independently compared Challenge and Solution exports.

## Exact independently executed verification

The earlier freeze `17cd7e9ac39d5c434a5a8ff97d36d96672eb0764` failed cross-export comparison because source-identical `beginHue` generated different auxiliary matchers in a single Challenge file versus split Solution modules. The repair co-locates the same proof-side definitions in `CactusDefs.lean`, byte-for-byte the 379-line Challenge prefix. Challenge is byte-identical; independent normalized source comparison verifies all 47 local/source declarations on both sides and all surviving proof module bodies are unchanged aside from imports. The new exact independent statement-closure check reports no mismatches. A compiler implementation detail of statement matching was repaired, not a theorem or an assumption.

| Check | Exit | Observed result |
|---|---:|---|
| Exact clean Git extraction + 39 strict Lean modules | 0 | Newly compiled with autoImplicit and relaxedAutoImplicit off; warning-as-error on the proof side. Exactly seven deliberate Challenge holes. Challenge: 439 lines/15,368 bytes, below Palomar hard caps (above its preferred 300 lines). |
| Complete transitive `leanchecker -v --fresh Solution` | 0 | Fresh replay of rebuilt Solution and dependency closure from the pinned environment. |
| Statement provenance and axiom audit | 0 | Seven identical headers, and four graph-domain definitions source-matched to pinned Formal Conjectures; 46 distinct actual queries, 45 standard-only and `CGap.hue_info` axiom-free. Finite decisions use `decide +kernel`, not native compiler trust. |
| Direct default Lean kernel proof export | 0 | Accepted independently rebuilt Solution export. |
| Direct NanoDa proof export | 0 | Accepted the same bytes under hard whitelist. |
| Direct verified con-ron proof export | 0 | Accepted the same bytes. |
| Static Comparator library comparison | 0 | Actual `Lake.Check.compareAt` and `Lake.Check.checkAxioms` passed for all seven targets and reachable statement/proof constants. |
| Independent 30-state, graph-atlas and boundary scripts | 0 | All additional finite falsification attempts reported PASS. |

Stock isolated export-mode comparator exit 1: this host blocked bubblewrap NETLINK_ROUTE before the isolated checker/build. The direct and static successes above are not an official isolated/hosted pass.

Stock isolated source-mode comparator exit 1: bubblewrap could not set up its private root-home mount on this read-only host, before dependency resolution/proof checking. No hosted claim.

Exact Git project tree: `483436f7c8133fb02b5a5777f1c90be9a132c84a`. The manifest pins Mathlib to `065356127b1dc0016f66b7283ce0ce2c4055aa55` and Lean to `v4.35.0-rc2` (githash `11acb17ec6b07a8f9e9173e6845197929540936b`).

Selected output checks:

```text
Fresh transitive Lean kernel replay:
replaying Solution with --fresh
Kernel fresh exit=0
2026-12-13T15:20:50Z
con-ron: accepted 8780 declarations (--verified)
examined 6460 constants
PASS Lake.Check.compareAt: exported theorem targets and transitive statement constants.
PASS Lake.Check.checkAxioms: exported proof dependencies under the configured whitelist.
```

SHA256 for independent exports and raw receipts:

```text
66b5ac9030c6989e36a0d4426d909049aa13f9b85fa04fb8dffb3fd5f1ef4b40  Challenge.ndjson
4de0b121998602c54d35e093d5dec0ce0733bbacb0d822df0040008f3f2ac00a  Solution.ndjson
a4d12f00b10c5f8644185846b1b6ded4140efb54e080279f8686ca7f38b6c273  rebuild.log
339190e8b207db4ea7c2e893ea813092b263c147e46848b041aeeb63ac07ea69  semantics.log
1c0b9b71caa0321e5876807c8a29a21e3c0c97895547d53b12d62d656bdae877  hue-audit.log
77be88df4c77ca8134dc32cd97920e838d4d71f1a8afc4154661640b04740363  paint-independent.log
7f3a2da294d62cd6cd59d91f578968b5159750547a972d6e419f6c1ff884bddb  random-cacti.log
884b2e53224d4922a2618b097bbb914201587d3d1f928b5fe0efa1d931e10ba5  same-profile.log
83d88d477253dcc20a1edbb7b85fe571573ff250316796a18b802ff3178c3004  static-comparator-core.log
230f021b0fc74f3f388200bfbe093a3ea47702f8720767d78be2598aac6d5549  direct-lean-export.log
fb749cf5eee9e8d43424feb57cf7ae53f0c493971a386556493bf3427e005442  direct-nanoda.log
d5f39071766f238263ac186c1b57dc5d652855d68395ee038fd0fa7a9dd6eb70  direct-con-ron.log
460124bfef6402658e602a37ee76b8a8d4d39e9370ece2586d0dc751ec9e62a5  official-export-comparator.log
393e5e34b89c7d1bb6831f86942dc71a624099f0d436fe63732a76ddce16c928  official-source-comparator.log
7cf86bf74887e2af58eef4628e4418720bdee8580f81c96707ce2b3eed811793  closure-diff.log
00348e03343ce0b708be1fb01a36f27ffa41de40e053d2cd90a0966c99e395eb  graph-fixtures.sha256
c27e5c463588a56114531c48034dd7e0cb88ff068301247f4f1beb1540127991  repair-diff.patch
```

SHA256SUMS covers the evidence and scripts. No push, registration, submission or external edit was performed.
