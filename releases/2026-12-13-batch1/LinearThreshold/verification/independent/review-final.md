# Independent final-scope audit: LinearThreshold

Exact final commit 3bc6f9c05b6fe4f52838be254cc23ab8e9c0a183,
work/2026-12-13/projects/LinearThreshold. This is a separate clean
source extraction and proof build, not an inheritance of run status
from LinearWest 5a65356. The older proof's independent receipt and
finite/source audit remain relevant to the unchanged mathematics.
No research worktree edits or external submissions/public actions.

## Exact scope

The two prior endpoint statements are unchanged: the quantitative
33-uniform 16-regular resolvable family for **every** N≥67,108,864
and a general finite sufficient criterion. For the new
`LinearTransversals.every_k_from_33 k L`, the inputs are every pair of
natural numbers k≥33 and L. It produces some M>L (arbitrarily many
blocks; **not** every M at each k), an edge set on all kM vertices,
and exactly rM distinct edges of size k, where
r=min(floor(k/2),floor((k+26)/3)). Every vertex lies on exactly r edges.
An injective indexing by (class,block) and the unique incidence of
each vertex in a block at every class establish r full parallel
classes. Different edges have intersection at most one. For every
ordinary transversal D it proves
(k+1)|D|>n+m and 245(k+1)|D|>246(n+m).
The stronger statement follows from the latter strictly without
rounding error. This establishes failure at every k≥33 with a
uniform relative margin, not the least such k; it makes no claim
on 5≤k≤32 or that the witnesses are connected. Upper bound k_min≤33
has the original Henning–Yeo meaning. Old exact `resolvable_33` at
k=33 has density 123/4165=(246/245)/34.

## Audited universal deduction and independent checks

### Common core and scale

For a base block count M0, base t, d=r−1, and b>0, let
u=kM0, H=((b+1)^k−b^k)^M0, F=b^(u−t), W=t^t(u−t)^(u−t),
Q=u^u. The certificate is exactly 2 H^r W^d ≤ F^r Q^d.
When k>1, u>0 and 2t≤u, this applies the prior switching and orbit
argument to size-tN hitting sets across r legal permutations of
n=uN points. The binomial distribution on weights t,u−t has its
mode at tN; because u−t>0, no mode denominator is accidentally
zero. The weighted generating sum upper bounds all such tN-sets,
and the weighted moment certificate bounds the exponential factor.

Let K=2krk and use L+K in scale to guarantee N>L+K. With
p=(1+2K)r+d and b0=5+2p+u+L+K, select N=2^b0. Then b0>L+K,
b0≥u+1 and uN+1≤2^(2b0). The overhead is bounded by
2^(2b0 p)<2^N, since 2b0 p≤b0²<2^b0. This uses a strict
inequality before cancellation. Thus no surviving tN-set, and any
smaller transversal would extend to one. Because M0≥1, M=M0N>L;
density scales by N: 246(k+r)M0≤245(k+1)t gives the advertised
strict margin after |D|>tN. It is existence with an explicit bound,
not a materialized list or efficient generator of these huge graphs.

### Small exact cases and k=33 compression

Read all 18 tuples for consecutive k=34..51 directly from
WestAll.lean and independently checked the side assumptions,
the r formula, t range, the inequality for the density margin,
and the full integer rational certificate. All pass; the worst
normalized doubled quotient is at k=38, <96053/100000.

Rechecked the three exact arithmetic comparisons in the replacement
k=33 compression: (A/B)≤1000/1013, 2C/D≤23,
23·1000^246≤1013^246. Hence 2 A^246 C≤B^246 D.
The exponent grouping identities yield the original 1,287,211-bit
comparison without asking a second kernel to directly normalize
the original large monomial: x exponent 11·246+14=2720,
v factor canceled at 3936, y exponent 15·246=3690,
z 327·246+18=80460, and w exponent 342·246+18=84150.
The three raw exact comparison sizes are 5317, 2641 and 2457 bits.
The earlier independent 1.287M-bit uncompressed certificate still
agrees. This is the same statement, with a smaller proof witness.

### All k≥52

Set M0=2,t=3,b=k,d=floor((k+23)/3). Here d+1=floor((k+26)/3)
is the min specified by the endpoint because k≥52. The density
inequality follows already from 492(4k+26)≤2205(k+1) on this
range. No unwanted parity or primality constraint is present.

The ordinary algebraic Bernoulli bounds imply
(1+1/m)^m≤11/4 for m≥50 and (1+3/m)^m≥18 for m≥97:
the first uses the decreasing (m+1)-exponent sequence
and the second the increasing m-exponent sequence, with exact
integer bases m=50,97. For k≥52 one can set m=2k−3≥101 in the
second inequality. They give 16H≤49k³F and
8·18·k³ W≤27Q. Multiplication gives H W/(F Q)≤1323/2304=147/256,
hence the doubled certificate ratio bounded by
(2·49k³/16)(147/256)^d. For base k=52,53,54, exact comparisons
put these upper bounds below 0.81668, 0.86471, and 0.91458.
For step k→k+3, d increases exactly by one and the factor
((k+3)/k)^3·1323/2304 is <1 by 5(k+3)≤6k and
(6/5)^3·1323<2304. Covers every residue by strong induction.
Independent exact arithmetic also exercised all k=52..160 and
finite scale parameter checks. No floats or numerical assumptions
enter the Lean theorem. Phase-specific machine decisions are
`decide +kernel`, not `native_decide`, external proof oracles
or declarations supplied as axioms.

## Sources and attribution boundaries

See the earlier independent LinearWest receipt ([original 2018 PDF](https://arxiv.org/pdf/1802.01825#page=7),
[2021 primary lower bound](https://doi.org/10.1016/j.dam.2021.07.004) and independent rational evaluation a=11/400
giving k_min≤60, plus 2024 regular random partition model and recent
2026 comparisons). The 2018 source already establishes failure for
all sufficiently large k; the new theorem gives the explicit complete
tail starting at 33 with prescribed regular/resolvable structure and
a uniform relative margin. The 2024 paper's “West bound” is a different
inequality; this answers progress on Henning–Yeo Problem 1, not that
West bound. Union-of-parallel-classes and switchings are known
methods; cite [Henning–Yeo 2024 Theorem 21](https://doi.org/10.1002/jgt.23051)
and standard enumeration work ([Blinovsky–Greenhill](https://arxiv.org/abs/1409.1314),
[Dudek–Frieze–Ruciński–Šileikis](https://arxiv.org/abs/1303.0400),
and [McKay–Tian](https://arxiv.org/abs/1908.06333)). This audit does not claim historical priority or
rule out stronger consequences derivable from other frameworks.

## Proof execution and receipts

Proof audit covers final 3bc6f9c exact sources. Compared with the
previous all-k core 6e2a437a7c35cb30bd17337b987852411f48e03e,
only WestApply.lean differs in proof/toolchain/configuration source;
it has the same bound33 theorem statement. It separates
`weight33` (same weighted count with an explicit 1+40=41 rewrite),
`mode33` (same binomial bound with explicit 41+894=935),
`scalar33` (same arithmetic and K/overhead), then feeds the result
to the unchanged selection theorem, using 15+1=16 explicitly.
No change to the three declared public statements, the short table,
large induction, scale, geometry, dependency pins or comparator
configuration. It is a proof-term performance change, not a change
of bound or family; see revision-proof.diff and revision-alignment.log.
Separate math checks were rerun on final exact files, rather than
used as a status inheritance.

Exact 19-module strict rebuild passed at 12:20:38 UTC. Only three
intentional isolated Challenge holes warn. All nine dependency
source heads match their pins and were clean. Matched all three
exact stand-alone headers and audited all 25 real axiom outputs:
20 [propext, Classical.choice, Quot.sound], three [propext, Quot.sound],
two [propext]; all endpoints use exactly the standard three.
Own Solution export SHA256 18bdefbe0aa31e4e5d45ba6220a6bb73bd2c5f869244a944710460fbb786a406.
Verified final source module/manifest identities are recorded
in source-sha256.txt.

## Completed independent verification on this exact SHA

| Check | Exit | Receipt |
| --- | ---: | --- |
| Clean strict 19-module source rebuild | 0 | 12:20:38 UTC |
| Actual axiom outputs and three source statements | 0 | 25 expected unique statements; standard whitelist only |
| Fresh transitive default Lean kernel (full import closure) | 0 | 12:20:38–12:30:27 UTC, 589 s |
| Standalone Lean default on exact own Solution export | 0 | 12:21:50 UTC |
| Standalone NanoDa on same export | 0 | 12:21:33 UTC |
| Standalone con-ron --verified --jobs=1 on same export | 0 | 12:22:30 UTC, 7078 declarations accepted, all 6802 checks satisfied |
| Exact exported types plus transitive axiom whitelist using pinned Lake.Check core | 0 | 12:21:41 UTC, static only |
| Standard isolated export-mode Lake Comparator | 1 | bwrap loopback NETLINK_ROUTE denied before checkers ran, no official pass |
| Independent integral/rational finite and symbolic-constant checks | 0 | final exact short table, k=33 compression, k=52..160, large induction constants |

Lean version 4.35.0-rc2 commit 11acb17ec6b07a8f9e9173e6845197929540936b;
Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. Fresh replay
checks from a fresh kernel environment, including imported declarations;
dependency binary caches were not rebuilt from sources. Source
alignment checks lexical headers independently and additionally uses
the official library's exported transitive matching.

Files, raw execution logs, scripts, exact source list, and exact
export hashes are pinned by SHA256SUMS. The older interim SHA
6e2a437 had direct Lean/NanoDa and static passes but its extra
full-import process was killed (137), properly recorded separately.
The evidence above only reports actual execution from 3bc6f9c.
No public pushes, PR, email, Palomar submission or registration.

Not an editorial acceptance or a Palomar registration.
