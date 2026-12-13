# Independent supplemental audit — triangle-distinct standalone package

**Exact audited source:** Git commit `ac6dd6dee5bbdce05f06415654a385958ea66f4a`, project tree `4d795c9d6c2e3e794ae52c0dd01d850a8eeda2d4` for `work/2026-12-13/projects/WOWII384b`. Separate private archive/extraction and brand-new project output directory; no reuse of the proof author's built modules or exports. Lean 4.35.0-rc2 (`11acb17ec6b07a8f9e9173e6845197929540936b`), Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; existing pinned, read-only dependency artifacts used. This is supplemental to, not a replacement or relabeling of, the independent core review at `8f00aaf6ce2131f56802f77692e92fa6df5de2dc`.

## Meaning of the five endpoints

Let g be the ordinary 2-domination number of a finite simple graph on n vertices: each vertex **outside** the selected set needs two distinct selected neighbors. A vertex’s triangle count is the number of unordered 3-cliques containing it. The spectrum T is the **set of attained counts**, not their sum or multiset; its size t includes zero if a vertex lies in no triangle. Triangle-distinct means the vertex count map is injective, equivalently t=n by the finite image-cardinality identity.

**Complete order-of-growth result.** `TriangleDistinctExtremal.triangle_distinct_upper` proves g³≤125n² for every triangle-distinct graph, with no connectivity, regularity, minimum-degree, or n≥1621 assumption on the upper side. `triangle_distinct_lower` quantifies **for every integer n≥1621, there exists a graph on n vertices** that is connected and triangle-distinct with n²≤625g³. It does not quantify “for all graphs” on that side or merely a subsequence. A graph on the existential finite vertex type can be transported to Fin n by relabeling. Taking cube roots, the maximum over connected triangle-distinct graphs is between `625^(−1/3)·n^(2/3)` and `5·n^(2/3)` for all such n, so it is Θ(n^(2/3)). The same holds without the connectivity restriction, since the upper bound remains and the connected witnesses still qualify. A maximum exists for these n because there are finitely many simple labeled graphs and the lower construction supplies a nonempty class. Lean proves the explicit integer bounds, not a separately named Landau-notation declaration. No best leading constant, exact value at each order, least threshold, or regularity of the witnesses is claimed.

**Separate partial result on WOW II #384b.** `large_spectrum` proves g≤floor(n−t/2) only if t≥60 or t is even and t≥56. The original [UHD catalogue #384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) and [pinned Formal Conjectures statement](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean#L32-L45) instead ask it for all connected graphs on n>2 vertices. The mathematical spectrum and floor statement are the same; the new theorem drops order/connectivity conditions but adds the explicit spectrum cutoff, and does **not** assert the unrestricted conjecture. For integer n,t,g, g≤floor(n−t/2) is equivalent to 2g+t≤2n, or 2q≥t with q=n−g. The quantified range covers t=56 and 58 and every t≥60. Arithmetic alone does not cover the remaining original cases.

**Two general ancillary bounds.** `defect_cube` states (g+t−n)₊³≤125t² using truncated natural subtraction; it does not assert a lower bound g+t≥n. `linear_bound` states 8g+5t≤8n+63. Both hold for arbitrary finite simple graphs, not only triangle-distinct ones. Under q=n−g the latter yields 8q≥5t−63. If the floor inequality fails, then for even t, 8q≤4t−8, implying t≤55 (largest even possibility 54); for odd t, 8q≤4t−4, implying t≤59. This is independent arithmetic supporting the stated high-spectrum scope, not a counterexample at smaller t.

## Pin/alignment checks

The old proof-core archive had 13 Lean files including `Axioms.lean`. All twelve non-audit mathematics modules are byte-identical in this pin. The changes are an import adjustment plus five added axiom probes, Challenge and Solution wrappers, Lake configuration, report/metadata and helper scripts; there is no changed inner proof. The new exact wrapper connections are the identically named inner upper/lower/defect/large declarations and `TriangleSpectrum.spectrum_bound` for the public `linear_bound`. The Challenge duplicates TriangleDomain byte-for-byte as a prefix and privately states the five theorem signatures independently of project proof imports. The Solution depends on Padded and never on Challenge. The normalized upstream declarations `IsKDominating`, `kDominationNumber` and `numTrianglesAtVertex` match Formal Conjectures `8d74a57aadafa82413b97f04af34c2b363427eef` in both bundled copies; the original `let T := …image…` and exact floor/casts match separately. This checks semantic alignment as well as spelling, but does not say the additional high-spectrum assumption belonged to #384b.

## Mathematical and finite evidence carried forward

* The upper argument packs one representative per triangle count, charges at most 1+binomial(d,2) representatives up through degree d, and combines a known random sampling/repair argument with a finite telescope in the nonincreasing failure probability. For t≤125 the cubic estimate follows from the trivial positive-part defect ≤t; otherwise r=floor(cuberoot t) and t<(r+1)³≤2r³ imply defect ≤5r², giving 125t² after cubing. For the linear bound, v=8/3 gives q≥5t/8−95/12; since 8q is integer one obtains 8q≥5t−63. Independent rational telescoping and the parity cutoffs were exercised in `arithmetic-audit.py`.
* The construction uses distinct sensors, ordered satellite cliques and a separate core clique. One closed-neighborhood cell per sensor plus the last core vertex partitions the graph; with just one selected point per cell, 2-domination would force all marks selected, which fails. Adding the first two core vertices to all sensors gives a matching set, so g=r²+2 for the constructed templates. Distinguishing all triangles and across the vertex classes, including the last-block/core interleave, was proved and independently checked in the earlier core review; current inner code is unchanged. For `B_r=6r³+9r²+1`, the maximal compatible-parity r≥5 satisfies B_r≤n<B_{r+2}. Width <62r² makes u≤30 in the quotient decomposition. Padding a stride-two pattern preserves injectivity and attains the requested order; n<B_{r+2}≤25r³ gives n²≤625g³. There is no hidden parity restriction.
* Reran the private independent adjacency-based witness audit from the earlier review, obtaining byte-identical raw output: n=1621,1622,2498,2500,3647,3649, with alternative tied-block order/padding at 1622 and 2498, and 98,380 consecutive order-arithmetic checks from 1621 to 100000. This recomputes the triangle counts via shared-neighbor bits, connectivity and both sides of the 2-domination certificate. Examples and numerical identities are separate corroboration, not the source of the universal claims.

## Literature refresh and provenance

* [Berikkyzy et al., Triangle-degree and triangle-distinct graphs](https://doi.org/10.1016/j.disc.2023.113695) introduced/developed this graph setting. Their [Problems 9 and 10](https://arxiv.org/html/2308.10978v2#S4) address existence of regular examples and edge counts, not the exact two-domination extremal rate.
* Recent [Zhang](https://arxiv.org/abs/2610.08478) and [Hak, Kozerenko and Serdiuk](https://arxiv.org/abs/2609.37978) and earlier [Stevanović et al.](https://arxiv.org/abs/2401.10971) address regular triangle-distinct graphs. The 7 December [Kumar et al. preprint](https://arxiv.org/html/2612.10822v1#S7) deals with dual-server domination, where the selected set has a globally consistent two-part split; its sharp/minimum-degree bounds are not this parameter's triangle-spectrum extremum. [Gagarin–Poghosyan–Zverovich, §2.3](https://doi.org/10.1016/j.dam.2011.07.004) already use random sampling and repairing insufficient domination; do not claim that alteration as new.
* Public-source searches rechecked triangle-distinct, K₃-irregular, triangle degree/spectrum, ordinary two-domination, order-of-growth and 2/3 terms. The live UHD catalogue and Formal Conjectures page still show the full original #384b separately. A public Palomar index refresh (revision 2642) returned no entries for `384b`, `K3-irregular`, `triangle-distinct domination`, or the combined formal definition names. The broad triangle-distinct string returned the same generic entries as the earlier scan (which checked the two recent generic bundles), not a matching title. No new antecedent for the exact extremal rate or all-order witness was located in these bounded checks. This is not a priority certification or assertion that another proof cannot exist.

## Reproduction and status limits

Use the exact Git tree and pinned toolchain above. The build runner archives that tree, computes the module dependency order, and compiles Challenge in a separate theorem-hole module with expected warnings; all proof-path warnings are fatal. With the pinned Mathlib dependency paths on `LEAN_PATH` and freshly built project objects first, `leanchecker -v --fresh Solution` asks Lean to replay the full imported closure; cached dependencies are replayed, not independently elaborated from Mathlib source. The direct exports run independently through Lean, NanoDa and verified con-ron; static comparison checks exact exported types/transitive declaration dependencies and the axiom whitelist. Even taken together these do not substitute for the [complete Palomar submission workflow](https://submit.palomar-registry.org/llms.txt). The scope of this delivery is a private independent supplemental review. No repository push, outward submission, registration or correspondence.

## Exact independent verification receipt

| Check | Exit | Observed result |
|---|---:|---|
| Clean exact-tree extraction + 15 strict Lean modules | 0 | New objects. Strict proof-side flags; only the five independent Challenge holes warned. Challenge 83 lines / 3,642 bytes; largest Lean source 242 lines. |
| Complete transitive `leanchecker -v --fresh Solution` | 0 | Fresh default Lean kernel replay across exact Solution’s transitive imported closure. |
| Exact statements, definitions, source identity, and axiom audit | 0 | 5 normalized headers/wrappers, 3 pinned upstream bodies in both copies, exact source 384b conclusion separately, 12 proof modules identical to prior independent core. Original 12 audit probes preserved and extended to 17 distinct names; each uses only propext, Classical.choice, Quot.sound. |
| Direct default Lean export replay | 0 | The exact rebuilt Solution export was accepted. |
| Direct NanoDa | 0 | Same export and strict standard whitelist. |
| Direct verified con-ron | 0 | One worker accepted 10,903 declarations on the same export. |
| Static Lake Comparator library checks | 0 | Exact Challenge/Solution exported target types and transitive statement constants; proof-dependency whitelist. |
| Stock isolated export-mode Lake Comparator | 1 | External bubblewrap could not create NETLINK_ROUTE socket on the review host, so neither of its sandboxed kernel jobs began. Direct gates are separate, not official full Comparator or intake acceptance. |
| Adjacency-based witness and rational checks | 0 | Old independent witness stdout byte-identical and rational/rounding diagnostics passed. |

Archived Git project tree: `4d795c9d6c2e3e794ae52c0dd01d850a8eeda2d4`.

Selected output checks:

```text
Fresh transitive Lean kernel replay:
replaying Solution with --fresh
Kernel fresh exit=0
2026-12-13T14:39:11Z
con-ron: accepted 10903 declarations (--verified)
PASS Lake.Check.compareAt: exported theorem targets and transitive statement constants.
PASS Lake.Check.checkAxioms: exported proof dependencies under the configured whitelist.
Exactly 17 recorded distinct axiom checks, solely the three standard axioms in each.
```

Independent SHA256 receipts:

```text
406c1e8fe33479dadce9157b08b758acc50e276c86f85593ca60182ecd47b5cb  Challenge.ndjson
80f93d37d2ebfc14da20f5611dd2bd59de8cb3dfff37711789c7812f280e7a75  Solution.ndjson
8bc834fbd39ca44618a38cee66f66b22371715629380ead141a552cc58930bc2  rebuild.log
80b3184355698123af93bd354133807e0731a0f65f49881b80a09a1328097d07  source-sha256.txt
57e54c805efda8cbc6224a44846aa4323f770bbbcf35481b049341403e2fdc46  semantics.log
71a418d2ad35570be8c975b8ab886393a0d1d369fbdf26668bcd681506efbc80  upstream-align.log
3ff2dcff8de2ee7af287024ffe390539f2b0779fe66638e8564774aa9b16f31a  witnessed-again.log
f2c86b304f57a7343e3fba8669a9dbfd7febb87af5233d90e57062ce513542f4  arithmetic-audit.log
36d556a9b028eebb52ae12aec23d7117152d959241e954462680a4dd5801d41c  refresh-prior.log
e1058b60afecab9805c0a4b5e33e3c5021a02bc9790170ab46819f46b3823ccd  static-comparator-core.log
28fcda2e6f5ab7f461989029fcaeaee3d69d69362f551274e07fbd644a18565f  direct-lean-export.log
25c62c644f57ca7dd12888e14bf3b72f629dfbcee4174f8c1f51f7b289b19cb8  direct-nanoda.log
a86a12f420b42f0ebc9e8fb8f88bbf24bfae551a9b8ccddd1381fa55b04f1e9c  direct-con-ron.log
0cf69d6f93a01c94151ce08167c04f4fc63cd33436aec29c9ef7e625c5dde7eb  official-export-comparator.log
```

SHA256SUMS covers the complete adjacent evidence and scripts. External writes: none.
