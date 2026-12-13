# Independent TwoGap review

Exact audited mathematical core: `5429c35aaf979274ea46c44289400d0011852efd`, tree `work/2026-12-13/projects/TwoGap`. Scope: private, read-only with respect to research worktree; entirely clean extracted source and newly built project objects. The worker's objects, proof exports, and experimental implementation were not reused. Pinned Lean 4.35.0-rc2 (`11acb17ec6b07a8f9e9173e6845197929540936b`) and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; clean pinned dependency repositories checked; same-pin read-only Mathlib cache/overlay used. Kernel and export details below.

## Exact mathematics and semantics

* For every connected finite simple graph with at least two vertices, set `n = |V|`, `m = |E|`, `c = m−n+1` (a nonnegative integer), `g = γ₂` and `a` the annihilation number. The upper endpoint is `g ≤ a+1+⌊c/3⌋`. The exact signed difference has that maximum at each rank across all graph orders. It does not classify equality graphs, fix order, answer the later fixed-order heuristic, or assert `γ₂ ≤ a+1` for all ranks.
* All four definition bodies in Challenge and GapDomain independently match freshly downloaded Formal Conjectures at `8d74a57aadafa82413b97f04af34c2b363427eef`: ordinary `IsKDominating`/least `kDominationNumber`, `degreeMultiset`, and `annihilationNumber`. Only vertices outside the selected set demand two distinct selected neighbors; there is no total-domination condition and no requirement of independence, connectedness, or a neighbor for a retained vertex. The annihilation definition takes degree submultisets with multiplicities and budget `m`, equivalent to choosing a least-degree prefix.
* The attainment endpoint is an actual witness on `Fin(6c+2)` for **each** natural c, with `7c+1` edges, `g=4c+2`, `a=⌊(11c+5)/3⌋`. For c>0, independently reconstruct c disjoint squares joined by bridges from the outgoing port of one to the opposite incoming port of the next, a leaf at each of the two nonports, and leaves at the two exposed ports. This is connected; each square vertex has exactly one nonsquare neighbor. The `2c+2` leaves are forced. If a square has ≤1 retained square vertex, some omitted square vertex has both of its square neighbors omitted, thus cannot meet a two-neighbor demand. Conversely choose all leaves and two opposite vertices on every square; every omitted square vertex sees both. All `4c` nonleaves have degree 3; take the `2c+2` degree-one terms first and then `⌊(5c−1)/3⌋` degree-three terms, giving the stated a. For c=0 it is K₂, n=2, m=1, g=2 and a=1, still exact.
* Cap endpoint: for every integer d≥2 and connected graph (it also permits the singleton), letting `q=n−g` and `E=∑(deg(v)−d)₊`, it proves `dq+E≥n−2`. Low-cutoff auxiliary endpoint for n≥2 is separately `2g≤m+ℓ+1` with `ℓ` the vertex count of degree exactly one, not a support count. One way to see the latter: sweep a connected order, assigning each nonleaf to one of two disjoint independent sets unless it already sees both colors. All noninitial vertices have at least one earlier neighbor; each rejection furnishes ≥2, so the number of rejected nonleaves is at most c. The complement of either color is 2-dominating, and their total size is at least `n−ℓ−c`.
* High-cutoff endpoint requires S of size a+1 with all degrees in S at most d, all degrees outside S at least d, and d≥3 (ties allowed). It asserts `dg+n≤d(a+1)+m+1`. Handshaking and the cap give this because `E+d(n−a−1)+∑_S deg(v)=2m` and maximality gives `∑_S deg(v)≥m+1`. This yields `d(g−a−1)≤c` when the signed difference is positive. In the complementary least-prefix cutoff ≤2, for n≥3 the sum of degrees at most two is at least m+1, and all leaves can be taken before the degree-two vertices; the cap-size prefix and the edge/leaf bound already imply `g≤a+1`. K₂ is separately valid.
* Audited frontier proof in detail. Reverse a connected growth order. Of processed vertices, B is a set of retained vertices each with a one-unit outstanding credit and T a disjoint set of omitted vertices each with at least one certified already-retained neighbor and a future neighbor. A marker in T does not claim that exactly one retained neighbor exists; it tracks only the accounting obligation. All other omitted vertices have two retained neighbors. The invariant is `|S|+(d−2)|T|≤d|U|+∑_S excess +|B|`, where U is omitted. Before the final vertex x, put b=#B-neighbors, t=#T-neighbors, e=(deg(x)−d)₊. Then `b+t+1≤deg(x)`. Keep if t>0 or b=0; remove the neighboring marks, satisfy every neighboring promise using x as a distinct new neighbor, and put x in B. Feasibility is `b≤(d−2)t+e`, including d=2. Omit otherwise, spending b old credits. If b=1 then `1+b+(d−2)=d`, and x is the only newly made promise. If b≥2 then `1+b≤d+e`, and x already saw two distinct retained vertices. Every nonneighbor marker still has an unprocessed neighbor, so no promise or credit is stranded. At the final x all remaining marks are adjacent. If T=∅ and |B|≥2, omit x. Otherwise keep to clear all T; if T=∅ then `1+|B|≤2`, and otherwise `1+|B|−(d−2)|T|≤e+2` using `|B|+|T|≤deg(x)`. The +2 end slack covers these cases, with no argument dividing by d−2. Mark bookkeeping does not remove vertices from the retained set, so spending a credit never removes a witness.
* The package has five statement endpoints with exact source-normalized and static-transitive matching; no project external axioms and no `sorry/admit/native_decide` or trusted compiler shortcut in Solution or imports. Only the five separate Mathlib-alone Challenge placeholders produce warnings. 25 actual `#print axioms` lines with 25 distinct expected names and exactly `propext, Classical.choice, Quot.sound` on each, independently parsed.

## Adversarial finite checks, not proofs

Independent C++ exact minimum ordinary 2-dominating subset and sorted-degree prefix for every connected unlabeled simple graph in graph6 counts 11,117 (n=8), 261,080 (n=9), 11,716,571 (n=10); independent Python graph atlas checks another 995 on n=2..7. Total 11,989,763, no violations of the asserted bounds. In the C++ run, tested low cutoff (3,304 instances), high cutoff (11,985,464), and d=2 separately in all instances. The expanded C++ run additionally verified connectivity on each input and tested all relevant integer caps (67,870,767 exact graph/cap pairs); above the maximum degree the inequality is monotone in d. Bicyclic max observed 1, including 236, 797, 2,678 bicyclic instances at n=8,9,10 respectively. Python additionally tested all connected growth permutations for n≤5 and sampled larger orders n=6,7. It exercised 106,536 keeps, 10,104 old credits spent on keep, 32,933 promises settled on keep, 45,996 new one-credit promises, 11,212 omissions with two or more old credits, 25,956 final keeps and 4,184 final omissions. Explicit chain subset and degree-prefix evidence up to c=120 plus brute-force exact optima for c=0..4: (n,m,g,a)=(2,1,2,1),(8,8,6,5),(14,15,10,9),(20,22,14,12),(26,29,18,16). Input hashes and scripts are recorded adjacent to this report.

## Literature and precedence boundary

* Original Graffiti.pc conjecture recorded by originators on [D. West's REGS problem page](https://www.dwest.web.illinois.edu/regs/2domann.html): conjectured `γ₂≤a+1` universally for connected graphs. It is already refuted; do not call this a first disproof. [Desormeaux–Henning–Rall–Yeo, Discrete Math. 319 (2014), 15–23](https://www.sciencedirect.com/science/article/pii/S0012365X13004792) covers all trees, and [X. Hua, Filomat 38(2) (2024), 637–643, Theorem 1.3](https://www.pmf.ni.ac.rs/filomat-content/2024/38-2/38-2-21-20290.pdf) covers all unicyclic graphs. Both are rank cases of the new package, not earlier gaps in rank 0 or 1.
* [Yue–Zhang–Zhu–Klavžar–Shi, Discrete Math. 343(6) (2020), 111707; arXiv:1904.12141 §2](https://arxiv.org/html/1904.12141) gives `G(t;1,…,1)` for `t≥4`, with `n=7t+1,m=8t,γ₂=5t,a=4t+⌊2t/3⌋` and rank t. Exact gap `⌈t/3⌉` already provides the same asymptotic slope and matches new optimum for t≡1,2 mod 3; the square-chain construction improves by one versus that family on t divisible by 3. Their Lemma 3.2(i) had already isolated cutoff `d*≤2` via reduction, so the idea that low cutoff deserves separate treatment is not new. Their §5 asks for graph characterizations, which the exact maximum does not give.
* Targeted checks of ordinary γ₂ together with annihilation and bicyclic/rank terms did not locate an earlier all-bicyclic or all-rank exact envelope; prior block-graph and restricted-cactus bounds in the cited papers are not a universal bicyclic theorem. Literature checks are bounded and do not establish unconditional originality or priority. Claim only the exact general envelope, complete attainability and distinctions above. Do not silently transfer statements about total domination or the distinct inverse-degree index.


Additional nearby results checked: [Caro–Pepper, Austral. J. Combin. 59 (2014), §5](https://ajc.maths.uq.edu.au/pdf/59/ajc_v59_p001.pdf) uses degree sequence index bounds on j-domination; the upper index in Theorem 5.2 itself depends on minimum dominating sets and its explicit Theorem 5.3 is a lower bound, neither the cyclomatic upper envelope. [Jun Qing, arXiv:2607.27246](https://arxiv.org/abs/2607.27246) proves the ordinary 2-domination upper median-degree bound (distinct Graffiti.pc #387). [Marko Jakovac, arXiv:2609.10795](https://arxiv.org/abs/2609.10795) settles a minimum-degree-two case for total domination, explicitly a different invariant.

## Submission boundary

The audited tree is the mathematical core, not standalone submission metadata. Project Challenge is 93 lines / 3,915 bytes and the largest Lean file is 116 lines, comfortably inside the current [Palomar source-audit limits](https://palomar-registry.org/how-to-submit). Its Challenge imports only the pinned Mathlib; all 17 source files are regular modules. This tree has `LICENSE`, pinned toolchain, manifest and Comparator config, but no `formalization.yaml`; a final submission needs that, a responsible/authorized owner and immutable public snapshot. [Current intake instructions](https://submit.palomar-registry.org/llms.txt) further require the exact complete reusable workflow with `mode: full`; local clean builds and Comparator components are not that workflow. No outside action was attempted.

## Verification receipt

| Test | Exit | Observed result |
|---|---:|---|
| Fresh exact Git extraction and 17-file strict rebuild | 0 | All project proofs elaborated from new artifacts; strict options on the Solution side. The proof-hole warnings occur only in the independent Challenge. |
| Transitive `leanchecker -v --fresh Solution` | 0 | Fresh rechecking succeeded across the exact Solution and its dependencies from the pinned environment. |
| Exact definition/header audit and 25 distinct axiom entries | 0 | All four reused definitions identical in normalized declarations to pinned upstream; five theorem headers identical in Challenge/Solution. |
| Full exported proof, default Lean kernel straight replay | 0 | Same independently built Solution export. |
| Full exported proof, NanoDa straight replay | 0 | Whitelist enforced with file-based export, exact same bytes. |
| Full exported proof, verified con-ron straight replay | 0 | Single-worker verified path accepted 7,844 declarations on the same export. |
| Static Palomar/Lake comparator components | 0 | `Lake.Check.compareAt` passed on all five exported targets and their transitive statement constants; `Lake.Check.checkAxioms` passed on whitelisted exported proof dependencies. |
| Stock isolated **export-mode** Comparator wrapper | 1 | Bubblewrap failed to establish loopback (`NETLINK_ROUTE: Operation not permitted`) before running kernels. This is not an official isolated pass or registration; the direct runs above are separate evidence. |
| Finite simulation and census | 0 | C++ checked each graph is connected and exact caps through maximum degree (higher caps follow by monotonicity). Separately Python verified ledger/witnesses, not used by Lean proofs. |

Exact Git project tree: `fb1a93fb274e603452ebb8308ba1e487003d3116`.

Selected output checks:

```text
Fresh transitive Lean kernel replay:
replaying Solution with --fresh
Kernel fresh exit=0
2026-12-13T13:09:56Z
Every graph verified connected; relevant exact cap/graph pairs: 67870767
con-ron: accepted 7844 declarations (--verified)
PASS Lake.Check.compareAt: exported theorem targets and transitive statement constants.
PASS Lake.Check.checkAxioms: exported proof dependencies under the configured whitelist.
```

Key SHA256 values:

```text
a12b3eb6f424527a51ffe6b659f0647c29fe5279ac340a5eaadc1c17868f387c  Challenge.ndjson
41496cd19543e4ecd5df63591fce53dcc3a8e4ca6be8ec84c3381685aa21f046  Solution.ndjson
5c82ef4a9581e84b0b85aa2b2ca2a66ac6a4964b086e73ec2993e62ae6d5ec4b  rebuild.log
d575229e9091a199e1e25b4029ef7af9635d6639c11d9e48d5f29575ba47cad4  semantics.log
94151edeeb090d5f0c614ad97ea49459fda7870879df3e339effa559ae8aff10  all-caps.log
da6f401ee3b9dae79ef2c2372e523d224a4942e24684e77152af4694c9df29bf  ledger-and-chain.log
d03797d9573bfaf99c99a2fa63a89a55f163d057626c43e8660855fd614e3349  static-comparator-core.log
5bbfd60f1ed5c7011e0c0a8dedfcc834490f3957195833a35264b4712d4b2d7d  direct-lean-export.log
1c3ef2c4a63532203617f0252e38e74bd82bf9fecbf359e504d7a7f450c29909  direct-nanoda.log
d106f1025ae0580c0b2afff8beb076e80862771affa817eac672447ba0dc5401  direct-con-ron.log
15666160144937d30c185bbe490345aa983747592c90338193dc2efb780b7e00  official-export-comparator.log
```

The complete local checksum manifest is SHA256SUMS. No push, external submission, or registration was performed.
