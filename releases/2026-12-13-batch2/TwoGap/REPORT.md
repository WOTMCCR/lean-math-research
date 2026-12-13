# The sharp cyclomatic envelope for 2-domination minus annihilation

13 December 2026 · private mathematical report

**Abstract.** The gap between the ordinary 2-domination number and the annihilation number is known to be unbounded even on cacti. We determine its exact maximum at every fixed cyclomatic rank. A reverse connected-order construction gives a bound in terms of any degree cap and its excess, without cycle decomposition. Paired independent sets handle the low-cutoff range. A chain of leaf-decorated squares attains the envelope at every rank. This result concerns the extremum, not the characterization of all graphs below or on it.

## 1. Problem and answer

All graphs are finite, simple, and connected. Let $n\ge2$ be the order, $m$ the size, $c=m+1-n$ the cyclomatic rank, and $\ell$ the number of vertices of degree one. Write $g=\gamma_2(G)$ for the smallest size of a set $D$ such that every vertex **outside** $D$ has at least two distinct neighbors in $D$. No condition is imposed on a vertex in $D$. Let $q=n-g$. Let $a=a(G)$ denote the largest number of entries from the degree multiset whose sum is at most $m$; equivalently, take the longest feasible prefix of the nondecreasing degree sequence.

**Theorem 1.** For each nonnegative integer $c$,

$$\max_{G:\, m+1-n=c,\; n\ge2} \big(\gamma_2(G)-a(G)\big)
  = 1+\left\lfloor c/3\right\rfloor.$$

Thus the old inequality $g\le a+1$ holds for every connected graph of rank at most two. It need not hold already at rank three. At rank three, for example, the construction below has $n=20,m=22,g=14,a=12$.

The lower family of Yue, Zhang, Zhu, Klavžar and Shi has gap $\lceil c/3\rceil$ at ranks $c\ge4$. It already gives the slope $1/3$ and it attains this maximum when $3\nmid c$. The new point here is a matching universal upper bound together with the missing one-unit improvement in the divisible residue class and witnesses at every rank. See [sources and limits](SOURCES.md).

## 2. Two complementary estimates

**Lemma 2 (degree cap).** For every integer $d\ge2$,

$$d q + \sum_v(\deg(v)-d)_+ \ge n-2.$$

Here $x_+=\max(0,x)$. In particular a maximum degree bound is not required.

*Proof.* Construct an order by starting at any vertex and adjoining vertices with a neighbor already entered. This is possible by connectivity. Process it in reverse, so each vertex except the last has an unprocessed neighbor. The already processed vertices form $S$. Mark them as omitted ($U$) or retained ($S\setminus U$), without later changing these choices.

A set $B$ of retained vertices carries one credit per vertex. A set $T\subseteq U$ still needs a second retained neighbor. Each marked vertex in $B\cup T$ has an unprocessed neighbor; a vertex in $T$ already has one retained neighbor, and every other omitted vertex has two. Keep the ledger

$$|S|+(d-2)|T|\le d|U|+\sum_{v\in S}(\deg(v)-d)_++|B|.$$

Start empty. Before the last step, let $b,t$ count neighbors of the new vertex $x$ in $B,T$, respectively. Then $\deg x\ge b+t+1$.

* If $t>0$ or $b=0$, retain $x$, remove all adjacent marks and add $x$ to $B$. Every removed promise is fulfilled. The necessary credit is $b\le(d-2)t+(\deg x-d)_+$: when $t\ge1$, use $b\le\deg x-t-1\le d-2+(\deg x-d)_+$.
* Otherwise $t=0,b\ge1$. Omit $x$, remove its adjacent $B$ marks, and put $x$ in $T$ exactly if $b=1$. For $b=1$ the cost is $1+1+(d-2)=d$; for $b\ge2$ use $1+b\le\deg x$.

Any old mark still present has not lost its last unprocessed neighbor. The new mark, if present, has such a neighbor by choice of order. At the last vertex every remaining mark is adjacent to it. For $t=0,b\ge2$ omit it, paying $1+b\le 1+d+(\deg x-d)_+$. Otherwise retain it. If $b\le1$, cost $1+b\le2$ suffices. If $t\ge1$, use $1+b\le\deg x\le2+(d-2)t+(\deg x-d)_+$. Now every omitted vertex has two retained neighbors, and the deficit is at most two. Since $|U|\le q$, the claim follows. The proof even works at order one.

**Lemma 3 (edges and leaves).** $2g\le m+\ell+1$.

*Proof.* Grow a connected order forward. Whenever possible add each nonleaf to one of two initially empty disjoint independent sets. Each rejected nonleaf has two distinct earlier neighbors, one in each set. Every noninitial vertex accounts for at least one edge to an earlier vertex and each rejection accounts for another. At most $c$ vertices are rejected. Since either independent set can separately be omitted from a 2-dominating set, $2q\ge n-\ell-c$, as desired.

## 3. Connecting degrees to the annihilation budget

**Lemma 4 (high cutoff).** If $S$ has $a+1$ vertices, with degrees at most $d$ on $S$ and at least $d$ outside $S$, and $d\ge3$, then $d(g-a-1)\le c$.

*Proof.* The degree sum $s$ of $S$ is at least $m+1$ by the definition of $a$. By double counting,

$$\sum_v(\deg(v)-d)_+ +d(n-a-1)+s = 2m.$$

Substituting in Lemma 2 yields the assertion.

*Upper bound in Theorem 1.* At $n=2$ the graph is a single edge, with $g=2,a=1$. For $n>2$, suppose $g>a+1$; in particular $a+1<n$. Choose $S$ as a lowest-degree prefix of size $a+1$. Its sum exceeds $m$. If its maximum degree is at most two, it must include all leaves: otherwise its entries are all ones with sum no more than $\ell\le m$ (distinct leaves have distinct incident edges at this order). Then $s=2(a+1)-\ell>m$, contradicting Lemma 3 under $g>a+1$. In the remaining case invoke Lemma 4 at its maximum degree $d\ge3$, giving $3(g-a-1)\le c$.

## 4. Sharpness

For positive $c$, arrange $c$ disjoint squares in a chain. In each square distinguish two opposite ports. Join the outgoing port of each square to the incoming port of the next by one bridge. Attach one leaf at each nonport and one at each exposed port at the two ends. At $c=0$ use a single edge.

The result has $4c$ degree-three vertices and $2c+2$ leaves, so $n=6c+2$ and $m=7c+1$. All leaves have to be selected. Every square needs two of its own vertices: if at most one is selected, an omitted vertex has both its cycle neighbors omitted, and can see at most one selected neighbor. Thus $g\ge4c+2$; equality follows by choosing opposite vertices on every square together with all leaves. Any annihilation submultiset has at most $2c+2$ ones and otherwise threes, so $3a\le m+2(2c+2)=11c+5$. Therefore

$$g-a\ge 4c+2-\lfloor(11c+5)/3\rfloor=1+\lfloor c/3\rfloor.$$

The upper bound forces equality, including $a=\lfloor(11c+5)/3\rfloor$. The formal proof derives both individual equalities by squeezing the lower and upper estimates, rather than requiring a separate explicit selected set.

## 5. Formal correspondence

The five statements in [Solution.lean](Solution.lean), namespace TwoDomination, correspond respectively to Theorem 1's upper bound and sharpness and Lemmas 2, 3 and 4. The solution does not subtract the graph invariants in natural arithmetic: it puts $a$ on the right of the inequality/equality. The expression $m+1-n$ is nonnegative by connectivity. The witness is an actual simple graph on $\mathrm{Fin}(6c+2)$, including $c=0$, not a numeric consistency claim. The proof imports neither the challenge nor experimental output. See [independent review](verification/independent/review-final.md) and [verification scope](VERIFICATION.md).
