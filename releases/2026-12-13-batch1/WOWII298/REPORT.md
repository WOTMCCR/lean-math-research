# Total domination and annihilation: a weighted covering proof and the four-cycle improvement

**Private research manuscript · 13 December 2026 · not submitted**

## Abstract

For every finite connected simple graph of order at least two we prove that the total domination number is at most the annihilation number plus one. If the graph contains a four-cycle, including one with chords, we remove the additive one. This is precisely the assertion of Written on the Wall II 298 for graphs of order greater than two, with the two-vertex case added separately. Two complementary estimates do the work. We establish a mixed transversal inequality and apply it to open neighbourhoods, taking special care of leaves. We also grow two total dominating sets while allowing one unresolved future vertex. A minimum-degree-sum argument combines the estimates. No search classification or external graph-theoretic bound is needed in the proof.

## 1. Statement and context

Let $G=(V,E)$ be a finite simple graph. Write $n=|V|$, $m=|E|$, $d_v=|N(v)|$, $\ell=|\{v:d_v=1\}|$ and $n_2=|\{v:d_v=2\}|$. Here $N(v)$ is the **open** neighbourhood. A total dominating set $D$ meets every $N(v)$, even for $v\in D$. Its least possible cardinality is $g=\gamma_t(G)$. We work with connected graphs of order at least two, so $V$ itself is feasible.

The annihilation number $a=a(G)$ is the largest cardinality of a subset $S\subseteq V$ with $\sum_{v\in S}d_v\le m$. Equivalently, choose a submultiset of the degree multiset with the largest possible cardinality subject to the same sum budget. Equal degrees count with multiplicity. We will produce a vertex set and map it to such a submultiset.

**Theorem 1.** If $G$ is connected and $n\ge2$, then
$$
 g\le a+1.
$$
If $G$ contains distinct vertices $a_0,b_0,c_0,d_0$ with edges $a_0b_0,b_0c_0,c_0d_0,d_0a_0$, then $g\le a$. There are no non-edge conditions on opposite pairs.

The University of Houston–Downtown [catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) dates problem 298 to 1 March 2007; see the [printed register, p. 174](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=174). The corresponding [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean) assumes $n>2$. The older general $+1$ question is usually called the total domination–annihilation conjecture.

For prior results see [Desormeaux, Haynes & Henning, 2013](https://www.sciencedirect.com/science/article/pii/S0166218X12003551) for trees, [Bujtás & Jakovac, 2019](https://doi.org/10.26493/1855-3974.1378.11d) for cactus and block graphs, [Hua, Hua, Klavžar & Xu](https://arxiv.org/abs/2111.03298) for quasi-trees and some composite graphs, and [Hua, Xu & Hua, 2023](https://doi.org/10.1016/j.dam.2023.01.018) for additional classes. Most directly, [Jakovac, 2026, Theorem 4, Corollary 5 and §4](https://arxiv.org/html/2609.10795v2) establishes the $+1$ bound at minimum degree at least two and explains the outstanding pendant-vertex case. It removes the additive constant at minimum degree two under an extra high-cutoff hypothesis. This is not in itself the four-cycle strengthening in the low-cutoff case. We retain the low/high degree split but use two new derivations which include leaves. The use of open-neighbourhood hypergraphs is classical; see [Henning & Yeo, §1.6](https://doi.org/10.1007/978-1-4614-6525-6). The argument below is independent of the structural graph estimates in [Henning & Yeo, 2007](https://doi.org/10.37236/983) and of any imported transversal theorem.

## 2. A mixed transversal inequality

**Lemma 2.** Let $(F_i)_{i\in I}$ be an indexed finite family of subsets of a finite set $X$, with $|F_i|\ge2$ for every $i$. Define $w(F)=2$ when $|F|=2$, and $w(F)=1$ otherwise. There is $D\subseteq X$ meeting every $F_i$ such that
$$
 6|D|\ \le\ 2|X|+\sum_{i\in I} w(F_i).
$$

**Proof.** Deleting duplicate constraints cannot increase the right-hand side and does not change the hitting requirement. Work with a set $\mathcal F$ of distinct constraints and let $W$ be their total charge. The induction parameter is $|X|$. If $\mathcal F$ is empty the empty set suffices. Throughout, variables left unused can be retained in the ground set.

1. **Choose a costly variable.** If $x$ belongs to constraints of total charge at least four, select $x$, remove it from the ground set, and discard all constraints containing it. The budget decreases by at least six, paying for $x$. The smaller solution handles every other constraint.
2. **Eliminate a pair.** Assume from now on that every variable meets constraints of total charge at most three. If a pair $P=\{x,y\}$ is present, each endpoint lies in at most one other constraint, necessarily of size at least three. Remove $x,y$ and all constraints touching them. If one endpoint meets all removed constraints, adding it to a smaller transversal suffices: the two variables and $P$ release at least six.
   
   Otherwise there are distinct constraints $T$ and $U$ with $x\in T$, $y\notin T$, $y\in U$, $x\notin U$. Exactly $P,T,U$ were removed. Add the constraint
   $$
   J=(T\setminus\{x\})\cup(U\setminus\{y\}).
   $$
   This is a subset of the smaller ground set, has size at least two and costs at most two, possibly nothing if already present. The net release is at least $4+2+1+1-2=6$. A smaller transversal meets $J$, so it meets $T$ or $U$. Add the endpoint belonging to the other constraint. This also covers $P$. Overlap of the two residual sets causes no difficulty.
3. **Forbid a variable.** Now every constraint has size at least three. If $x$ occurs in at most two triples, remove $x$ from the ground set and from each constraint. All resulting sizes are at least two. Only triples through $x$ can increase in charge, by at most two units altogether. The smaller ground set pays for this, and every transversal of the reduced instance is a transversal of the original one.
4. **Regular remainder.** Otherwise each variable belongs to at least three triples and has total incident charge at most three. It therefore belongs to exactly three triples and nothing else. Counting incidences in both directions shows that every constraint is a triple and their number is $|X|$. The budget is $3|X|$. Choosing any variable as in step 1 now releases five units, giving $6|D|\le3|X|+1$. Both $6|D|$ and $3|X|$ are divisible by three, so the surplus one disappears.

One can finally intersect any transversal with $X$ without losing any hit. This proves the indexed assertion. $\square$

The coefficients are attained on a single pair and on the four triples of a four-point set. For comparison, the classical uniform-hypergraph bound of Chvátal & McDiarmid, *Small transversals in hypergraphs*, Combinatorica 12 (1992), 19–26, gives $4\tau\le |X|+m_3$ on triples. Neither that theorem nor a claim of historical priority for the mixed inequality is needed here.

## 3. Degree weights, including leaves

**Lemma 3.** For a connected graph of order at least three,
$$
 6g\ \le\ 3n+2\ell+n_2.
$$

**Proof.** Give degree-one, degree-two and higher-degree vertices weights $5,4,3$ respectively. These have the stated sum. Every degree is positive, and adjacent leaves would form a two-vertex component, which is impossible here.

Let $S$ consist of the supports, the neighbours of leaves. For each support choose one adjacent representative leaf. The representatives form a set $L$ of size $|S|$, disjoint from $S$, since each leaf has a unique neighbour. Each support has exactly one neighbour in $L$. Put $R=V\setminus(S\cup L)$. In particular, **extra leaves remain in $R$**. Preselect $S$. This covers every leaf, including the extra ones.

Let $T$ be the supports of degree two with no neighbour in $S$. Each $v\in T$ has one representative leaf and just one remaining neighbour in $R$. Take the set $Y$ of these remaining neighbours. Different supports may force the same vertex, so $|Y|\le |T|$. Preselect $Y$ as well. Its own vertices already see $S$, and all of $T$ now see $Y$.

Put $X=R\setminus Y$. Let $I$ consist of all vertices still seeing neither $S$ nor $Y$. For $v\in I$ take the constraint $F_v=N(v)\cap R$, which lies in $X$. An uncovered support has precisely $d_v-1$ choices, at least two since it is not in $T$. An uncovered non-support has no neighbour in $L$ or $S$, so all of its neighbours remain. It cannot itself be a leaf. Thus Lemma 2 applies. If $D$ is the resulting transversal then $S\cup Y\cup D$ is total dominating.

Here is the full accounting. Use one unit from each support and all five units of its representative to pay six per support. Reserve three further units at each $v\in T$ and three at each $y\in Y$; this is at least $6|Y|$. These vertices have no outstanding constraints. Each remaining support has at least two units left for its charge if uncovered. Every vertex in $X$ pays two variable units; if it is uncovered, it has degree at least two and pays charge two at degree two and one at larger degrees. This fits its weight. The resulting inequality is
$$
 6|S|+6|Y|+2|X|+\sum_{v\in I}w(F_v)\le 3n+2\ell+n_2.
$$
Apply Lemma 2 and use the union bound on cardinalities. $\square$

This estimate attains equality on $K_4$ and $C_6$. No modification of the graph, deletion of a leaf or uniqueness of a forced neighbour across different supports was assumed.

## 4. Two growing sets with one common promise

**Lemma 4.** For a connected graph of order at least three,
$$
 2g\le m+\ell+2.
$$
If a four-cycle exists, $2g\le m+\ell$.

**Proof.** For $U\subseteq V$ write $e(U)$ for its internal edge count and $l(U)$ for the number of **original** leaves in $U$. For a fixed nonnegative integer $c$, call a nonempty set $U$ attainable if it is the union of two sets $A,B$ satisfying
$$
 |A|+|B|\le e(U)+l(U)+c
$$
and the following two obligations:

* every vertex of $U$ sees $A$;
* either every vertex of $U$ sees $B$, or there is **one** $v\notin U$ adjacent to $U$ such that every vertex of $U$ sees $B\cup\{v\}$.

The two sets can overlap. We call $v$ in the second alternative a promise.

Suppose $U$ is proper. Take the promised $v$ if needed; otherwise choose any outside vertex adjacent to $U$, possible by connectivity. Write $x\in U$ for an old neighbour of $v$. Add $v$ to $B$. All old vertices are now covered twice. As $x$ belongs to the union, interchange the two sets if necessary so that $v$ sees the first. If $v$ has an outside neighbour $z$ still unadded, use $z$ as the next promise for the second set. The new internal edge $vx$ pays for the one new membership. Otherwise add $x$ to the second set so that $v$ sees it. This costs at most two memberships in total. Every neighbour of $v$ is now old, so either at least two new internal edges are present, or $v$ is an original leaf and one internal edge plus its leaf credit suffices. Thus attainability extends to $U\cup\{v\}$.

A maximum-cardinality attainable set is consequently all of $V$. At that point a promise is impossible. Both sets are total dominating, giving $2g\le m+\ell+c$.

For $c=2$ choose a vertex $v$ of degree at least two and different neighbours $u,z$. Such a vertex exists because the graph is connected with more than two vertices. Start with $U=A=\{u,v\}$ and $B=\{v\}$, promising $z$. Three memberships are paid by one edge and $c=2$.

For a four-cycle in cyclic order $a_0,b_0,c_0,d_0$, start with the two adjacent pairs $\{a_0,b_0\}$ and $\{c_0,d_0\}$. Each vertex sees both pairs. There are at least four edges, paying for all four memberships with $c=0$. Extra chords do not affect the argument. $\square$

In Lean the internal edge count is doubled: summing internal degrees avoids division throughout the induction.

## 5. The cutoff argument

**Proof of Theorem 1.** For $n=2$ the only connected simple graph is one edge. The entire vertex set is total dominating and a singleton degree fits the budget, proving the $+1$ bound. For $n\ge3$ let $t=0$ in the presence of a four-cycle and $t=1$ otherwise. Set $k=\max(g-t,0)$. By Lemma 4,
$$
 k\le g\le n,\qquad 2k\le m+\ell.
$$
Choose a $k$-element set $S$ of minimum degree sum $P$. Exchanging one member with one outsider shows $d_x\le d_y$ whenever $x\in S$ and $y\notin S$.

**Low cutoff.** Suppose all vertices in $S$ have degree at most two. If $S$ contains all leaves then $P+\ell\le2k$, giving $P\le m$. If a leaf lies outside $S$, all selected vertices are leaves. Since distinct leaves use distinct incident edges here, $P=k\le\ell\le m$. This includes the empty selection.

**High cutoff.** Otherwise let $d=\max_{x\in S}d_x\ge3$. Every outside degree is at least $d$. Write $W(v)$ for the weight from Lemma 3. For $j=d_v$,
$$
 dW(v)\le3j+6(d-j)_+ .
$$
At $j=1$ this says $5d\le6d-3$, and at $j=2$ it says $4d\le6d-6$. For $j\ge3$ it follows from $d\le j+2(d-j)_+$. Now $\sum_v(d-d_v)_+=kd-P$ by the exchange property. Using Lemma 3 and the degree-sum identity,
$$
 6kd\le6gd\le d\sum_v W(v)\le 6m+6(kd-P).
$$
Cancel $6kd$ to get $P\le m$. Hence in both cases $a\ge k$, as required. $\square$

## 6. Verification and scope

The four public-facing declarations in the private draft cover Theorem 1 (the exact catalogue statement and the all-nontrivial-graphs consequence), Lemma 2 and Lemma 3. The two variants of Lemma 4 are machine-checked intermediate theorems. The Lean proof uses the same minimum-sum set argument, not an unverified assumption that an ordering exists. Its equivalence to the original annihilation definition is needed only in the easy direction: a feasible vertex subset maps to a feasible degree submultiset. All formal statements and trust boundaries are detailed in [README.md](README.md).

The author of the research brief selected the overall goal and verification requirements. OpenAI GPT-6.3 Astra derived the proof, wrote the Lean development and manuscript, and ran local tests. Separate automated reviewers examined the derivation and formalization. This is not human peer review. Formal correctness is distinct from public acceptance and historical priority; no first-discovery assertion is made. No online submission is part of this manuscript.
