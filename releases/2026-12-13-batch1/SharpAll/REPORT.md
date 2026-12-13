# The equality cases for total domination and annihilation

**A structural classification of all finite connected simple graphs, and a one-step answer for quasi-trees**

Private research manuscript · 13 December 2026 · prepared for CCR (WOTMCCR). See [provenance](SOURCES.md) and [verification](VERIFICATION.md) for the precise scope of the automated work.

## Abstract

For a finite simple connected graph with at least two vertices, let $g$ be its total domination number and let $a$ be the maximum number of degrees whose sum is at most the number of edges. We characterize the equality $g=a+1$. Among graphs that are not cacti there is just one type: a theta with three internally disjoint paths each of length $1$ modulo $4$, covering the entire graph without extra edges. The cactus cases are obtained by a local tree certificate, cycle replacement, and a bare-cycle exception. For quasi-trees the test requires at most one replacement. The proof moves a defect in a two-colouring along one parity of a path. This makes a proper theta, or even a spanning theta with one extra edge, incompatible with equality. We also describe a linear-time recognition procedure which does not compute either of the two numerical invariants.

## 1. What is classified

All graphs have the hypotheses in the abstract. Let $n,m,\ell$ be the numbers of vertices, edges, and leaves. Total domination requires **every** vertex, including each selected vertex, to have a selected neighbour. Put $g=\gamma_t(G)$, the minimum cardinality of a total dominating set. Writing $d_1\le\cdots\le d_n$ for the degrees,
$$a=a(G)=\max\{s:\ d_1+\cdots+d_s\le m\}.$$
Call equality $g=a+1$ **sharpness**. A cactus is a graph in which no edge belongs to two different simple cycles. Cycles with the same undirected edge set are identified. A theta consists of three simple paths joining two distinct ends, disjoint except for these ends. At most one is a single edge. Its lengths are measured in **edges**.

**Theorem 1 (complete classification).** Sharpness holds if and only if one of the following two disjoint conditions holds.

* **Cactus.** The graph is a cactus and admits the following certificate. In the current induced graph, one may stop at an entire cycle of length not divisible by four, or at a tree with the marking rule below. Otherwise one must choose a cycle of length $4k+2$ for which all neighbours outside the cycle occur at just one position $r$, and at least one such neighbour exists. Keep $r$ and one of its cycle neighbours; delete the other cycle vertices and repeat. At a terminal tree, mark all leaves, mark no vertex of degree greater than two, and require that every vertex have **exactly one** marked neighbour.
* **Exceptional theta.** The graph consists exactly of three paths as above, of lengths $4k_i+1$, $i=1,2,3$, with $k_i\ge0$. No other edges or vertices are present. Here $m=n+1$, $2g=m+1$ and $2a=m-1$.

For example $K_2$ is a positive case: mark both vertices. A four-cycle is a negative case. The smallest positive noncactus has lengths $(1,5,5)$, hence $n=10,m=11,g=6,a=5$. Allowing three length-one paths would not describe a simple graph.

The [cactus argument](CACTUS.md) is included, with a [proof of the covering and cutoff inequalities](BOUND.md). In particular the right-hand side of Theorem 1 depends only on graph structure and local labels. Neither a bound on the cardinality of an unknown minimum dominating set nor a call to an annihilation oracle occurs in it.

**Theorem 2 (quasi-trees).** Suppose $G$ is not a tree but some vertex deletion leaves a tree. Within this class, the sharp cases are precisely:

1. a bare cycle of length not divisible by four;
2. a unicyclic graph whose cycle has length $2$ modulo $4$ and precisely one externally occupied position, reducing in one step as above to a tree with the stated marks;
3. the exceptional theta of Theorem 1.

This answers the question following Theorem 1.2 in [Hua, Hua, Klavžar and Xu](https://arxiv.org/html/2111.03298v2#S1). The authors work with nontrivial quasi-trees there; for the broader convention including trees, add the marked-tree case from Theorem 1. The paper already proves the upper bound on quasi-trees. The aim here is equality, not that upper bound. Earlier work on theta graphs and the limits of the prior-art search are recorded in §8.

## 2. The strict inequality and how to contradict it

By the companion argument, $g\le a+1$; when $2g\le m+\ell$ its cutoff argument gives $g\le a$. Conversely every feasible $a$-element degree multiset has sum at least $2a-\ell$. Thus
$$g=a+1\quad\Longleftrightarrow\quad m+\ell<2g.$$
The basic case $K_2$ is direct. See [Appendix A, §2](CACTUS.md) and [Appendix B, §5](BOUND.md) for the complete proof. This criterion is also valid when degrees one and two occur together. It rules out sharpness as soon as there are two total dominating sets with combined cardinality at most $m+\ell$.

Use a nonempty set $S$ of already placed vertices, covered by two membership sets $A,B$ with union $S$. Each placed vertex must see both sets, with one exception allowed: a single named future vertex outside $S$, adjacent to $S$, may be counted temporarily in one prescribed set. One future vertex may meet several obligations. If $|A|+|B|$ does not exceed the number of edges induced by $S$ plus its number of ambient leaves, this state excludes sharpness.

Indeed, add the promised vertex to its prescribed set, or if none is promised add any vertex adjacent to $S$ to either set. All old obligations are met. The newcomer sees at least one colour. For the other colour, if necessary promise a new outside neighbour or, if none exists, add an old neighbour to the deficient set. The extra cost besides the new vertex is then at most one; it is needed only when every neighbour is already inside. At this step there are at least two new internal edges, unless the newcomer is an ambient leaf, which contributes an edge and a leaf. So the budget persists. Connectivity and finiteness give two total dominating sets at the end, with no promise remaining.

A binary colouring of $S$ costs $|S|$. A vertex is **mixed** if it has neighbours of both colours in $S$. An unmixed vertex with an internal neighbour can always be repaired for one extra membership by including that neighbour in the missing colour. If there is an outside neighbour of the unmixed vertex, a promise can replace this unit of cost. These descriptions refer to the proof construction, not to a model of approximate domination.

## 3. Cycle restrictions, with no cactus hypothesis

On a cyclic list indexed $0,\ldots,q-1$ use the periodic pattern $A,A,B,B,\ldots$. When $4\mid q$ every vertex is mixed, so the $q$ cycle edges pay for a complete seed. Thus a sharp graph cannot contain such a cycle, even with chords.

For odd $q$ start at a prescribed position $0$. Use $A$ when $(i+s)\bmod4<2$, with $s=0$ if $q\equiv1\pmod4$ and $s=1$ if $q\equiv3\pmod4$. Every position except possibly zero is mixed: the rule is automatic away from the join, and the shift makes the two neighbours of $q-1$ opposite. If the cycle does not span, connectivity allows position zero to be chosen with an outside neighbour. A promise now pays for the sole defect. Consequently **every nonspanning cycle in a sharp graph has length $2$ modulo $4$**.

## 4. Why a theta must be isolated

A noncactus contains a theta. To see this, start with two distinct simple cycles sharing an edge. Orient the second listing to begin with that edge of the first cycle. If it leaves the first cycle, take the segment from the last cycle vertex before the first exit to the first return, including a return to the initial vertex if required. Its ends are distinct since it started after the shared edge and the listing is simple. Its interior is off the first cycle. If both vertex sets coincide, use an edge not in the other cycle as a chord. More generally, interchange the cycles first if necessary to detect a departure. The two arcs between the segment ends and the segment itself give the three paths. Conversely two of the cycles in a theta share an arm but have different edge sets. This proves the exact obstruction equivalence.

Take any theta in a sharp graph. Write its ends as $a_0,b_0$, the edge lengths as $L_1,L_2,L_3$, its vertex set as $S$, and $M=\sum L_i=|S|+1$. Each pair of lengths sums to a cycle length. If the omitted path has an interior vertex, that sum must be $2$ modulo $4$. At most one omission is exceptional. In that case the two known sums imply that the other sum is even, and §3 excludes a multiple of four. Subtracting pairs of congruences now gives
$$L_1\equiv L_2\equiv L_3\equiv d\pmod4,\qquad d\in\{1,3\}.$$

Give each arm the same pattern $A,A,B,B,\ldots$ starting at $a_0$. The common residue guarantees agreement at $b_0$. Every internal vertex is mixed, leaving at most the two end defects. If $S$ induces even one more edge beyond the $M$ path edges, two repairs cost at most $|S|+2=M+1$, which excludes sharpness. In particular a spanning theta in a sharp graph has exactly its path edges.

If $S$ is not spanning, choose a position $x$ adjacent to an exterior vertex. If it is an end, promise the exterior vertex there and repair the other end. Otherwise let $t$ be its internal index along an arm, counted from $a_0$. Modify **only that arm**, as follows:

* for even $t$, exchange colours at odd indices $1,3,\ldots,t-1$;
* for odd $t$, exchange colours at even indices $t+1,t+3,\ldots,L_i-1$.

Neither end changes colour. At each internal target other than $x$, the two witnesses are both changed or both unchanged. When $t$ is even, one first neighbour has flipped and the first neighbours on the other arms have not, making $a_0$ mixed. For odd $t$ the same reasoning at last neighbours makes $b_0$ mixed. The only possible defects are therefore $x$ and the opposite end. Use one promise and one repair. This costs $|S|+1=M$, again impossible. This establishes the universal rigidity statement: in a sharp graph **any theta must be the entire graph**.

For precision, the edge count used here can be verified by internal degrees alone. The ends each have three distinct arm neighbours and every other vertex has two. The sum of those lower bounds is $2(|S|+1)$. Equality of edge counts in the spanning case forces equality at every vertex; thus the listed neighbours really are all its neighbours. The formal definition of the exceptional theta uses coverage, simplicity and edge count instead of a redundant universal non-edge condition.

## 5. The two remaining residue classes

### All lengths $4k_i+3$

Write $K=\sum k_i$. Select both ends and all internal indices congruent to $0$ or $3$ modulo $4$. This selects $2k_i$ internal vertices on each arm: the terminal indices $4k_i+1,4k_i+2$ are unselected. Every internal target has a selected neighbour; add a neighbour of each end if needed. Now $g\le 2K+4$, whereas $m=4K+9$. Strictness fails.

### All lengths $4k_i+1$

For a total dominating set, let $d_j$ be the bit of position $j$ on an arm of length $L=4k+1$. Every internal target uses the exact path neighbourhood, so $d_j+d_{j+2}\ge1$ for $0\le j<4k$. We claim
$$
\sum_{j=1}^{4k}d_j\ \ge\ 2k+(d_{4k}-d_0)_++(d_1-d_{4k+1})_+,
\qquad y_+=\max(0,y).
$$
The even interior positions split into $k$ pairs $(2,4),(6,8),\ldots,(4k-2,4k)$, each costing at least one. Pairing instead $(0,2),(4,6),\ldots,(4k-4,4k-2)$ and including $d_{4k}$ gives the second even bound $k+d_{4k}-d_0$. Applying the even argument from the other end gives the odd bounds. For $k=0$, both positive-part terms vanish. In Lean a four-step induction proves the same inequality.

Sum over the arms. If $a_0$ is selected it contributes one; otherwise a selected last neighbour is required at $b_0$, supplying one unit among the first positive-part terms. Symmetrically $b_0$ or the second terms supply another unit. Thus $g\ge 2K+2$. With $m=4K+3$ and no leaves, the strict criterion holds. Since $2a\le m$ and $g=a+1$, we obtain $g=2K+2$ and $a=2K+1$ exactly.

This completes the noncactus branch. The cactus proof in [Appendix A](CACTUS.md) gives the other branch of Theorem 1, including the two-vertex base case.

## 6. The quasi-tree question

A nontrivial quasi-tree has a cycle and a vertex $z$ whose deletion leaves a tree. Thus $z$ hits every cycle. The exceptional theta is itself a quasi-tree: removing a branch vertex leaves a tree of paths meeting at the other branch vertex.

For a sharp cactus with a proper cycle, apply Theorem 1 and write $r$ for the unique occupied position of a cycle used in the first reduction. The vertex $z$ cannot be $r$, because deleting $r$ would disconnect the remaining cycle path from the nonempty exterior. Upon reducing the cycle, $z$ is therefore removed or is the newly made leaf. No cycle can remain in either case, since every original cycle contained $z$. Hence the first reduction already gives a coded tree. In reverse, an entire cycle, a one-step reduction to a coded tree, or the exceptional theta is sufficient by Theorem 1. The graph in the one-step case is unicyclic because adding back the deleted path attaches a single cycle at $r$. This proves Theorem 2.

## 7. Recognition without computing $g$ or $a$

**Corollary.** With adjacency lists the equality property can be recognized in $O(n+m)$ time. The accompanying [C++ implementation](checks/recognize.cpp) is a separately tested illustration, not a formally verified extraction.

1. A connected 2-regular graph is a cycle. If exactly two vertices have degree three and all others have degree two, trace each of the three paths from one degree-three vertex until its next vertex of degree different from two. If all three end at the other degree-three vertex and each length is $1$ modulo $4$, accept. If not, continue rather than reject: two cycles joined by a path have that same degree pattern.
2. From each vertex of degree at least three, follow every incident chain of degree-two internal vertices to its next vertex of degree different from two. When the endpoint is the starting vertex this is a terminal cycle. Process it once, rejecting a length other than $2$ modulo $4$; otherwise keep one edge and discard the other internal vertices. Every chain is traversed at most twice in this pass.
3. Require the remaining induced graph to be a tree and check its marks in one postorder traversal. Leaves are forced to one, vertices of degree greater than two to zero. At a non-root vertex, the already determined marks of its children force the parent's bit to be one minus their sum. Reject a nonbinary demand or inconsistent requirements; the root requires child sum one. Every non-leaf has a child and so acquires its own bit before its parent is processed. This also shows that the tree labels, if they exist, are unique.

For correctness in step 2, every proper cycle of a sharp cactus is terminal and has the required length ([Appendix A, Lemma 3](CACTUS.md)). The different terminal loops have disjoint internal vertices. Pruning one does not turn another into a bare cycle: even at a shared root a retained leaf edge remains. Thus they may all be processed in any order, and necessity implies that the resulting tree must pass. Conversely the reverse operations on the accepted tree attach simple cycles only at their roots, ensuring the cactus condition and providing precisely the certificate in Theorem 1. A noncactus missed by the theta test cannot pass that reconstruction. The traversal count and the tree pass give the claimed complexity. See [checks and reproduction](CHECKS.md).

## 8. Sources and limits

The general inequality, tree characterization, cactus and block questions, quasi-tree upper bound, and tree-like subclasses have substantial antecedents. In particular [Yue, Zhu and Wei (2020)](https://doi.org/10.1016/j.amc.2020.125240) are credited with bounds for generalized theta graphs. Their complete text has not been checked here for overlap with the isolated numerical formulas. We make **no** separate priority assertion about those formulas. The central candidate contribution is the necessity across *all* connected graphs together with the resulting complete classification, in particular the one-step answer for quasi-trees.

[Appendix A](CACTUS.md), [Appendix B](BOUND.md) and [the source ledger](SOURCES.md) distinguish the prior tree and upper-bound results, the published cactus problem and the exact statement of the quasi-tree question. All theorem claims concern finite undirected simple graphs. The formal endpoints are in Solution.lean; neither novelty, complexity of the C++ code nor registration status is a statement about what the Lean kernel has proved. This private research does not claim historical priority, peer review, or external acceptance.
