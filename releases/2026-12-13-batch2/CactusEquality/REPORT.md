# Equality between total domination and one plus the annihilation number

**A local characterization of extremal cacti and a triangle obstruction for block graphs**

Private mathematical manuscript, 13 December 2026. Prepared on commission for CCR (WOTMCCR) by an autonomous mathematical research system. Authorship, priority and submission have not been certified.

## Abstract

We give a reduction and a local certificate for the equality cases asked for in Problems 5.1 and 5.2 of Bujtás and Jakovac. A sharp connected cactus is either a cycle whose length is not divisible by four, or it reduces to a locally labelled tree by turning certain pendant cycles of length two modulo four into pendant edges. The tree labels require exactly one marked neighbour per vertex, every leaf marked, and no marked vertex of degree greater than two. Conversely, every graph passing this test is sharp. In a general connected graph of order greater than three a triangle precludes sharpness; in particular the answer to the block graph question is negative. A two-cover construction, a parity obstruction for occupied cycle positions, and a direct primal-dual proof on forests give the characterization without taking any external graph theorem as an axiom.

## 1. Scope and definitions

All graphs are finite, undirected and simple. Unless otherwise specified they are connected and have at least two vertices. Write $n,m,\ell$ for the number of vertices, edges and degree-one vertices. A set totally dominates if every vertex, including each member, has a neighbour in the set. Let $g=\gamma_t(G)$ be the least size of such a set. For the degrees $d_1\le\cdots\le d_n$ write
$$a=a(G)=\max\{s:\sum_{i=1}^s d_i\le m\}.$$
Equivalently one may maximize the cardinality of any submultiset of degrees of sum at most $m$. Call a graph **sharp** if $g=a+1$. A cactus has no edge common to two distinct simple cycles. Different starting points and directions of traversal of the same edge set do not give distinct cycles.

**Theorem A (cactus, Problem 5.1).** A cactus is sharp if and only if it admits the following recursive certificate. Every test is in the *current induced graph*.

1. A tree may stop if a subset $P$ of its vertices contains all leaves, has no member of degree greater than two, and every vertex has exactly one neighbour in $P$.
2. An entire cycle may stop if its length is not divisible by four.
3. Otherwise take a cycle of length $4k+2$ with exactly one position $r$ having neighbours outside the cycle. Keep its first edge $rs$ in either direction from $r$, delete the other $4k$ vertices of the cycle and continue on the remaining induced graph.

This is an existential certificate with a stronger necessity property: in a sharp graph **every** proper cycle can be reduced and both choices of the retained edge work. Thus a deterministic test may choose an arbitrary proper cycle. Each reduction creates a leaf at its root, so once any reduction has occurred the terminal object cannot be a bare cycle. Indeed old leaves lie outside the next cycle and their incidences survive. In reverse, replace a leaf edge of a certified smaller cactus by a cycle of length $4k+2$ at its support, removing the leaf; one may use successive replacements with the stated local conditions. The direct recursive criterion, rather than any historical tree grammar, is the formal conclusion.

**Theorem B (block graphs, Problem 5.2).** There is no sharp connected block graph that is neither a tree nor a triangle. In fact **every** connected graph on more than three vertices containing a triangle has $g\le a$.

The problems in [Bujtás–Jakovac, 2019, p. 201](https://amc-journal.eu/index.php/amc/article/download/1378/1284#page=19) are numbered 5.1 and 5.2, not the numbers 10 and 11 used in the earlier author manuscript. The paper had already proved the upper bound $g\le a+1$ for both classes. We do not claim this special-case inequality as new. See §8 for the distinction between two non-equivalent examples in different versions.

## 2. A strict numerical criterion and two coverings

**Proposition 1.** For every connected graph on at least three vertices,
$$g=a+1\quad\Longleftrightarrow\quad m+\ell<2g.$$

Our companion covering argument, included in [the appendix](BOUND.md) and proved in the present source tree, gives $g\le a+1$. Its cutoff step also yields $g\le a$ as soon as $2g\le m+\ell$: in that case take $t=0$ in the cutoff implication, regardless of four-cycles. Conversely any $a$ degrees sum to at least $2a-\ell$ since all degrees are positive. A feasible multiset therefore gives $2a\le m+\ell$, so $m+\ell<2g$ forces $g>a$ and hence equality. For $K_2$ we have $(m,\ell,g,a)=(1,2,2,1)$ and both sides are true; both vertices are marked in its tree certificate.

In the remainder we use **strictness** on an induced vertex set: every total dominating set $D$ there satisfies $2|D|>m+\ell$, with the counts taken in that induced graph. The Lean implementation doubles this inequality again so that edge counts are degree sums. In particular a pair of total dominating sets $A,B$ with $|A|+|B|\le m+\ell$ disproves strictness.

Here is the two-set extension argument used below. Grow a nonempty set $S=A\cup B$. Every currently required vertex sees each of the two sets, except that one set may be temporarily augmented with one promised vertex $v$ outside $S$ adjacent to $S$. When there is a promise, put $v$ in that set. Otherwise take an arbitrary vertex adjacent to $S$ from outside and put it in either set. All old obligations are then met. The new vertex $v$ sees at least one set already, because it has a neighbour in the old union. For the other set, promise a neighbour outside the enlarged union if one exists; otherwise put any old neighbour into that other set. A duplicated membership costs at most one. The increase in the sum of the two cardinalities is at most
$$|N(v)\cap S|+\mathbf 1_{\{v\text{ is a leaf of the ambient graph}\}}.$$
Indeed this quantity is at least one, and in the only case where a second unit might be needed, all neighbours are old, so it is at least two. As $S$ grows, its internal edge count increases by $|N(v)\cap S|$. The temporary promise cannot remain at the end. The same argument works if a fixed root has a permanent exemption from seeing one of the two sets. The exemption stays with its labelled set when the set carrying the temporary promise changes.

**Triangle consequence.** In a triangle with a neighbour $w$ outside at $a$, write $b,c$ for the other two vertices. Start on $\{a,b,c\}$ with $\{b,c\}$ and $\{a\}$, promising $w$ for the latter. The initial sum is three, paid for by three internal edges. Finish as above and use Proposition 1. Connectivity supplies such an exterior edge whenever the triangle is not the whole graph. Every cycle of a block graph lies in a clique: a cycle is 2-connected and hence lies in a block, which is complete. Thus a connected non-tree block graph contains a triangle. If it has only three vertices, it is exactly that triangle. This proves Theorem B.

## 3. A rooted construction and the cycle interface

Fix a cycle $C$ of length $q$ in a connected cactus, labelled $0,\ldots,q-1$ cyclically, and delete just its cycle edges. The resulting components $H_i$ each contain exactly one cycle vertex $i$. To see this, a chord creates a second cycle sharing an arc. A path outside the cycle joining two distinct cycle vertices can be chosen with all internal vertices off the cycle. Together with a cycle arc it is again a different cycle sharing an edge. Thus neither possibility occurs. Every vertex connects to the cycle by connectivity. The same argument holds at every induced connected stage. In Lean an equivalent labelling of vertices is constructed from the ordinary edge-disjoint cycle hypothesis; no separation axiom is imposed on the theorem.

Call $i$ **occupied** when $H_i$ has a vertex other than its root. All non-root vertices keep their full ambient neighbour sets in their own component. Let $\ell_i$ count the ambient leaves in $H_i$; the root is never an ambient leaf.

**Lemma 2.** In a nontrivial $H_i$ prescribe one of two sets that must contain the root, and independently one of the two sets that must cover the root. There are sets with these properties covering every non-root in both colours, of combined size at most
$$m(H_i)+\ell_i+1.$$

*Proof.* Take the root in the prescribed set, and a first neighbour in the prescribed covering set. The latter membership may be in the same or the other set. The root already has the required neighbour. The new vertex sees the first set; use the extension rule for the missing obligation, promising a further neighbour if possible. The initial root costs one unit; the first neighbour and all later vertices obey the charging rule in §2. The non-root leaf charge there is exactly an ambient leaf charge. The proof does not require the attachment to be bipartite. ∎

Choose two membership lists $P,Q$ of cycle positions; they need not be complementary. A position sees a list if at least one of its two neighbours belongs to it. Suppose:

* $|P|+|Q|\le q$;
* every unoccupied position sees both lists;
* every occupied position belongs to at least one list and sees at least one list.

Then the graph is not strict. At each occupied position prescribe one listed membership and locally cover the colour not already supplied by a cycle neighbour (choose either if both are supplied). Use Lemma 2. Add the root to the second set if both memberships were requested. This costs at most $m(H_i)+\ell_i$ plus the number of memberships at $i$. At a bare position simply provide the requested memberships. The union of the local sets in each colour is total dominating. Their total cost is at most
$$\sum_i m(H_i)+\sum_i\ell_i+q=m+\ell.$$
This argument does not require any common colour between the root's required membership and its already supplied coverage.

## 4. The three cycle patterns

**Lemma 3.** In a strict cactus no cycle has length divisible by four. Every proper cycle has length $2$ modulo four and exactly one occupied position.

*Proof.* Use the interface from §3. First consider complementary lists. Whenever the two neighbours of a position have opposite colours, it sees both. A position carrying one colour always sees at least one colour. Thus colour failures are allowed precisely at occupied positions.

* For $q=4k$, repeat $A,A,B,B$. Every position sees both.
* For an odd proper cycle put an occupied vertex at $0$. Colour $i$ by $A$ when $(i+s)\bmod4<2$, and by $B$ otherwise, taking $s=0$ for $q\equiv1$ and $s=1$ for $q\equiv3$. All positions other than zero see both colours, including the last. This also works for $q=3$.
* For $q=4k+2$, put an occupied vertex at $0$. If another occupied position $j$ is odd, use the same period-four pattern at indices $i$ up to and including $j$, and at indices $i-1$ thereafter. Only $0,j$ can fail to see both colours. In particular the junctions are harmless when $j=1$ or $q-1$.

It remains to handle at least two occupied positions all of the same parity, taken even. Fix a positive occupied $j$. Put $0$ in both lists, put every other even position congruent to $2$ modulo four into $P$, and every other even position congruent to $0$ into $Q$. Every odd position now sees both lists. For odd memberships take into $P$ the indices congruent to $3$ modulo four and into $Q$ the translate of these indices by $j$ around the cycle. Each contributes $k$ memberships. The former set covers every even position except $0$ and the latter every even position except $j$. Hence $0$ and $j$ see at least one colour each; all other even positions see both. Every occupied position has a membership, and the total count is $(2k+2)+k+k=q$. The interface again contradicts strictness. An exterior attachment exists in a proper cycle by connectivity. ∎

## 5. Exact cost of a terminal cycle

Write $q=4k+2$, with $k\ge1$, for a proper cycle whose only occupied position is $0=r$. Keep $r$ and its neighbour $s=1$ and delete the other $4k$ vertices, obtaining a connected cactus $G'$ of order at least three. Indeed the exterior is nonempty; no exterior vertex is adjacent to a non-root position of this cycle. The retained edge is pendant. Exactly $4k+1$ edges disappear and exactly one new leaf is created: $r$ still has a neighbour in the exterior, $s$ becomes a leaf, and all exterior degrees are unchanged. Thus
$$m+\ell=m'+\ell'+4k.$$

**Lemma 4.** $g=g'+2k$.

*Proof.* For each cycle position $i$ write $d_i=1$ when it is selected and $d_i=0$ otherwise. At any position with no outside help the constraint is $d_{i-1}+d_{i+1}\ge1$ with cyclic indices. The sum over all $2k+1$ odd targets counts every even variable twice, so at least $k+1$ even vertices are selected. The sum over the $2k$ non-root even targets forces at least $k$ odd vertices, and if the root lacks outside help it forces $k+1$ by including the root constraint.

Given a total dominating set of $G$, keep its exterior choices, select $r$, and select $s$ exactly if the root lacks exterior help. This dominates $G'$: the new leaf sees the root, the root is covered, and exterior vertices lose none of their possible helpers. The preceding two lower bounds save at least $2k$ in either case.

Conversely a total dominating set of $G'$ must contain $r$. Keep it and all other choices, including $s$ if present. Add the cycle indices congruent to $0$ or $3$ modulo four. There are $2k+1$ such indices including $0$, already selected. This pays at most $2k$ additional memberships and covers every non-root cycle target; no old target loses its helper. Taking minima gives both inequalities and hence the claimed difference. ∎

Combining the two identities proves exact equivalence of strictness on both sides.

For an entire cycle the degree-two sum gives $m=q$ and $\ell=0$. If $q$ is odd the sum of all covering constraints gives $2g\ge q$ and parity makes it strict. For $q=4k+2$ both parity classes require $k+1$ selections, again strict. For multiples of four the first pattern in §4 precludes strictness. Only these inequalities, not an unproved formula for the cycle optimum, are needed.

## 6. A self-contained tree endpoint

For a tree $T$ of order at least two, strictness is equivalent to $2g\ge n+\ell$ because $m=n-1$. The correspondence between sharp trees and saturation of the $(n+\ell)/2$ bound is known from [Desormeaux, Haynes and Henning, 2013](https://doi.org/10.1016/j.dam.2012.09.006). [Rall, 2005, Lemma 10](https://bibliotekanauki.pl/articles/744287.pdf) proves that total domination equals the open packing number of a tree. The local labelling condition below is a saturation reformulation of these facts, not a claim of a separate new tree theorem. We give all details because the formal proof is self-contained and the resulting test does not compute either original invariant.

An open packing $P$ is a set whose open neighbourhoods are pairwise disjoint; equivalently no vertex has more than one neighbour in $P$. In a forest without isolated vertices, take any remaining set of targets $T_0$. A **contested** vertex has at least two neighbours in $T_0$. If every target had two contested neighbours, the subgraph induced on the union of the targets and the contested vertices would have minimum degree at least two. A nonempty finite forest cannot do this, because a component on $r$ vertices has degree sum $2r-2$. In the formalization this tree edge count is obtained by growing a connected induced set. A vertex joining it cannot have two neighbours in it, since a simple path between them would close a cycle.

Take a target $x$ with at most one contested neighbour. Select that neighbour $y$ if it exists, and otherwise select any neighbour. Delete all targets hit by $y$. No remaining target shares any neighbour with $x$: a shared neighbour would have been contested, and would therefore have been $y$ itself. Recurse. The selected neighbours form a cover of the targets; the targets $x$ chosen for the recursion form an open packing of at least the same size. For all targets every total dominating set must be at least the size of any open packing, by disjointness. Thus a packing of size $g$ exists.

Now for any open packing $P$,
$$2|P|\le\sum_{x\in P}\deg x+\#\{\text{leaves in }P\}\le n+\ell.$$
If strict, take $|P|=g$. Equality throughout forces every leaf into $P$, every selected non-leaf to have degree two, and every vertex to have exactly one neighbour in $P$. Conversely these three local conditions force the equalities in the display. Every total dominating set must hit the $|P|$ disjoint neighbourhoods, so $2g\ge n+\ell$ and the tree is strict. The code thus yields a checkable mark set, with no dependence on a previously classified tree family.

## 7. Assembling the classification

Induct on the order of a connected cactus. If there is no cycle, §6 applies. If a cycle covers the graph, there are no chords and the end of §5 applies. Otherwise rotate any proper cycle to start at an occupied position. Lemma 3 forces it to be terminal and of length $4k+2$ under strictness. Lemma 4 and the edge/leaf identity transfer strictness to its smaller induced cactus and back. This proves the recursive equivalence, and Proposition 1 (including its two-vertex check) proves Theorem A. Every reduction can be certified by the list of retained cycle indices and the final local mark set or final cycle. No numerical optimization is needed in the characterization.

## 8. Two different constructions in the literature

The **published 2019 paper** on p. 201 joins disjoint hexagons by a path of length three. It reports $n=14,m=15,g=8,a=7$. This example is sharp as stated, also apparent by reducing its two cycles to obtain the six-vertex path. In particular, the path construction and the observation about lengths two modulo four are **not** claimed as new here.

In contrast, the [earlier author manuscript, p. 19](https://omr.fnm.um.si/wp-content/uploads/2018/03/TD-Annihilation-Cactus-Block-6.pdf#page=19) and [Jakovac, 2026, v2 §4](https://arxiv.org/html/2609.10795v2#S4) give an example identifying selected vertices of $k$ hexagons. Already for $k=2$ the stated equality does not hold. This is a correction to that example alone, not to the upper bounds of either paper.

Use cycles $(0,1,2,3,4,5)$ and $(0,6,7,8,9,10)$. There are twelve edges, ten degree-two vertices and one degree-four vertex, so $a=6$. The six vertices $0,1,2,3,7,8$ totally dominate. For a lower bound at least two vertices are needed from each of $\{0,2,4\}$ and $\{0,7,9\}$ to cover the opposite targets, hence at least three in their union. The two disjoint triples $\{1,3,5\}$ and $\{6,8,10\}$ each need a selection to cover the non-root even positions. If each had just one selection these would be $3$ and $8$, leaving $0$ uncovered. This requires three more vertices, proving $g=6$, not $7$. The finite example is verified independently in the proof files by a concrete adjacency table and covering inequalities.

## 9. References and provenance

* Csilla Bujtás and Marko Jakovac, [Relating the total domination number and the annihilation number of cactus graphs and block graphs](https://doi.org/10.26493/1855-3974.1378.11d), *Ars Mathematica Contemporanea* **16** (2019), 183–202. Published problems 5.1, 5.2 and the separate manuscript version in §8.
* Wyatt J. Desormeaux, Teresa W. Haynes and Michael A. Henning, [Relating the annihilation number and the total domination number of a tree](https://doi.org/10.1016/j.dam.2012.09.006), *Discrete Applied Mathematics* (2013). Tree endpoint and constructive classification.
* Douglas F. Rall, [Total domination in categorical products of graphs](https://doi.org/10.7151/dmgt.1257), *Discussiones Mathematicae Graph Theory* **25** (2005), 35–44. Lemma 10, open packing on trees.
* Marko Jakovac, [Settling the total domination-annihilation conjecture for graphs with minimum degree two](https://arxiv.org/abs/2609.10795v2), version 2. Cutoff technique and §4.
* The [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph) definitions of total domination, degree multiset and annihilation are retained from the pinned Apache-2.0 source. The published equality questions are not presented as entries of that catalogue.
* See [the companion proof](BOUND.md) for antecedents of the weighted covering estimate. The proof system and automated assistance are documented in [the private metadata](formalization.yaml).

This paper presents a candidate contribution with local formal evidence, not a certified discovery date, an exhaustive literature review, or an accepted registry record. Its main claims are the cactus classification and the negative answer for block graphs, not the previously established tree identities, a first investigation of these graph classes, or the already published path construction.
