# The positive spectrum of 2-domination minus annihilation at fixed order

13 December 2026 · mathematical report

Let $G$ be a connected finite simple graph of order $n\ge2$, size $m$, cycle rank $c=m+1-n$, and $\ell$ leaves. Write $g=\gamma_2(G)$ for the smallest size of a set $D$ such that every vertex **outside** $D$ has at least two neighbors in $D$. Write $a=a(G)$ for the largest size of a submultiset of its degrees with sum at most $m$, and $q=n-g$. Brackets $[E]$ denote indicators.

The maximum gap is **not monotone** in the order. At $n=20$ it is two, at $n=21$ only one, and at $n=22$ two again. Every positive threshold after the first shows the same isolated drop. The return at $n=22$ also costs one more independent cycle than usual.

## Results

**Theorem 1 (fixed order).** At each $n\ge2$,

$$\max_{|V(G)|=n}(g-a)=\left\lfloor\frac{n+16}{18}\right\rfloor-[n\ge21\text{ and }n\equiv3\pmod{18}].$$

**Theorem 2 (feasibility and sparsity).** Fix $r\ge0$. A gap of at least $r+1$ is possible exactly at the orders satisfying

$$n\ge18r+2,\qquad r=0\text{ or } n\ne18r+3.$$

At each such order the smallest cycle rank is

$$c_* = 3r+[(r=0,\ n=3)\text{ or }(r\ge1,\ n=18r+4)].$$

The smallest size is $n-1+c_*$. One graph attaining both has gap **exactly** $r+1$. Thus imposing upper budgets on both size and rank requires just that these minima fit; all positive gaps through Theorem 1's maximum occur.

**Theorem 3 (rigidity at minimum order).** For $r\ge1$ and $n\le18r+3$, the gap is at least $r+1$ exactly when $n=18r+2$ and there are $3r$ disjoint induced squares whose vertices all have degree three, with every vertex outside the squares a leaf. In particular there need not be a prescribed chain of squares. Contracting the squares gives a tree, since the count of remaining edges is one below the count of contracted vertices. Each square corner has just one external edge.

We prove these statements via a rigidity result for a packing potential. Part II reproduces the full earlier order and rank estimates we need; it is included to avoid requiring another proof package. The order bound there is for upper budgets and does not imply the missing-residue phenomenon.

## Part I. Exact order and structure

### Rigidity of marked instances

Use the notation of Part II, §§1–2. In particular $H$ has labels $k_v\ge D_v=\deg_H v$; a packing $U$ must satisfy $\deg_U(v)+2\le k_v$ for every $v\in U$. Write $p$ for its maximum size, $w(k)=4,9,14$ for $k\le1,k=2,k\ge3$, respectively, and

$$F=\sum_{v\in H}w(k_v)-4e(H)-18p.$$

**Theorem 4 (marked rigidity).** For connected nonempty $H$, $F\ge3$ if and only if there is a collection of $b$ pairwise vertex-disjoint induced squares all labeled three, every remaining vertex has label at most one, and $e(H)+1=|V(H)|+b$. In that case $F=4$.

We strengthen the forward direction by requiring robustness. For any set $J$ of external vertices with at most three edges into the instance, an optimum packing can be chosen that tolerates all of $J$ selected (on its own side) and meets at most $\max(0,u-2)$ of the $u$ edges from $J$. In particular it avoids all endpoints for $u\le2$. This is a claim about vertices of the packing only, not about those in $J$.

Proof by induction on order. A singleton must have label at most one; its empty packing works. For a bridge the proof from Part II shows that a loss of one in combining optima would force $F\le2$. Thus there is no loss and $F=F_A+F_B-4$ with $F_A,F_B\le4$. Apply induction to both sides. One side has at most one external edge; include the opposite side in its external demand so it avoids the bridge endpoint entirely. The other side meets its original demand. The two tilings combine, and $e(H)+1=|V(H)|+b$ follows by adding the two identities. This proves the bridge case.

Consider a bridgeless instance, with every ambient degree $D\ge2$. Any nonempty proper subset with at most three crossing edges is connected, since each component requires at least two. For a deletion of $T$, $R=V\setminus T$, $b=e(T,R)$, the total potential on $R$ is at most $4\lfloor b/2\rfloor$. When $j$ vertices selected from $T$ have no neighbors left in $R$,
$$F\le F_R+\sum_{T}w-2\sum_T D-2b-18j.$$

Here $b$ denotes boundary size, not the number of squares. If $x$ has label two, its two neighbors $y,z$ must both have labels at least three; otherwise the basic three-vertex deletion selecting $x$ gives at most $32-12-18=2$. They cannot both have degree two by the alternative two-selection in Part II. Write $s=D_y+D_z$; the rounded bound there forces $s=5$ or $6$. For $T=\{x,y,z\}$ we have $b=s-2-2[y\sim z]$; $R$ is nonempty and $2\le b\le4$. The displayed formula with $j=1$ forces $F_R\ge4\lfloor b/2\rfloor$. Explicitly the only possibilities $(s,b)$ are $(5,3),(6,2),(6,4)$. The first two require $F_R\ge4$, the last requires $F_R\ge8$, by $F\le F_R+15-2s-2b$. Thus if connected then $b\le3$ and $F_R=4$; by induction choose an optimum tolerating both $y,z$ selected. If $y,z$ are adjacent $b=2$ and no crossing hits; if not, at most one hits. In both cases $y,z$ themselves obey their labels. If disconnected then $b=4$, the two components each have two crossings and potential four, and their optima both avoid all endpoints by induction. Either way we can select two instead of one, impossible.

Thus all labels are at least three. A degree-two vertex with label at least four can be selected alone, with cost at most $14-4-18+10=2$, impossible. If the degree-two vertices are independent, the final bound in Part II actually gives $F\le0$. Otherwise take adjacent degree-two vertices $x,y$. Delete the union of their neighborhoods, selecting $x,y$. The bound $10|T|-36$ with $|T|\le4$ forces four distinct vertices $a,x,y,b$ along the resulting path, all of degree two (each higher degree would cost at least two more); all labels are therefore three. If $a,b$ are adjacent this is an entire four-cycle. Any pair is feasible and optimum. For at most two external edges choose two untouched vertices; for three external edges one opposite pair has at most one hit, which it tolerates. If $a,b$ are nonadjacent, there are two crossing edges to a nonempty connected residual $R$, and the displayed formula forces $F_R\ge3$. By induction choose an optimum there avoiding the two crossing endpoints. Add $a,x,b$ rather than just $x,y$, a contradiction. This proves the claim.

Conversely a packing takes at most two per square: if three or more are selected, one has both cycle neighbors selected. A vertex of label at most one is never selected. Hence $p\le2b$. Using $e(H)+1=|V(H)|+b$ and $\sum w=4|V(H)|+40b$ gives $F\ge4$. Part II gives $F\le4$.

### Only cap three can attain the threshold

Take $r\ge1$, $n\le18r+3$ and $g-a\ge r+1$. Let $d\ge3$ be the degree cutoff of Part II, §1; write $E_d=\sum_v(\deg v-d)_+$. Its degree-sum inequality implies

$$P_d=18m-18E_d-dn-18dq\ \ge 18+18dr-dn \ \ge18-3d.$$

For $d\ge9$, let $h$ count degrees at least three and $t$ count degree two. A maximum cut gives $h\le2q$; also $h+t\le3q$, by repeatedly selecting a degree-two vertex and deleting it and its remaining neighbors (at most three vertices), then taking a larger side of a maximum cut of the remaining high-degree vertices. Thus $P_d\le8dh+9t-18dq\le(9-2d)q$, too small if $q\ge2$. Otherwise $q=1$, $h\le1$ (any two high vertices are feasible together), giving $P_d\le8d+27-18d<18-3d$.

For $4\le d\le5$ use $P_d\le0$. For $6\le d\le8$ the additive bound in Part II, §3 applied once more to the nonempty nonleaf instance has slack at least $3d-17$. To see this, after just one reduction invoke the already proved nonpositive bound on the residual. The isolated, degree-one, adjacent label-two and free-vertex reductions all save at least $3d-17$ by their stated costs (in particular a free selection saves at least $3d$ since $D\le k-2$). The remaining marked reduction has net cost at most $-12,-15,-14$ respectively. With no label-two vertex left the maximum-cut charge is at most $9-2d$ per vertex. Thus $P_d\le17-3d$.

Thus $d=3$. For actual graph degrees as labels,

$$P_3+3E_3\le 3F$$

by summing $9k-18(k-3)_+-3+3(k-3)_+\le3w(k)-6k$ at every vertex. Hence $F\ge3$. In the decomposition from Theorem 4 all non-square vertices now have degree one, since $G$ is connected and nontrivial. For $b$ squares the handshake identity gives $2m=n+8b$ and $m+1=n+b$, so $n=6b+2$. Part II gives $18r+2\le n\le18r+3$, whence $n=18r+2$ and $b=3r$. Conversely any such graph has $m=21r+1$, $\ell=6r+2$, $q\le6r$, and $3a\le m+2\ell=33r+5$. These imply $g-a\ge r+1$. This proves Theorem 3.

### Why the second extra vertex costs a cycle

At $n=18r+4$ with $r\ge1$, suppose $g-a\ge r+1$ and $c=3r$. Part II's high-cutoff inequality $dr\le c$ forces $d=3$. At this cutoff

$$n-2\le 3q+E_3\le m-1-3r=n-2.$$

The left inequality is the degree-cap lemma, the right the degree-sum estimate. Thus $E_3\equiv2\pmod3$, so $E_3\ge2$. But $P_3\ge18+54r-3n=6$, and $3F\ge P_3+3E_3\ge12$. Theorem 4 again forces $n\equiv2\pmod6$, impossible. We need $c\ge3r+1$. At $n=3$ the only connected two-edge graph is a three-vertex path, with $g=a=2$, so rank zero cannot attain gap one there either.

### Matching constructions

Write $s=n-(18r+2)$. Begin with the square-chain graph in Part II at rank $3r$, including the single edge for $r=0$. Its parameters are $m_0=21r+1$, $\ell_0=6r+2$, $q_0=6r$, $g_0=12r+2$, $a_0=11r+1$. This settles $s=0$. In what follows $x$ is one of its terminal leaves and $t$ counts vertices of degree two in the new graph. We use $3a\le m+2\ell+t$ by charging the shortfall from degree three.

* At $s=1$ only $r=0$ is permitted. The triangle has $g=2,a=1,c=1$.
* At $s=2,r=0$, the four-vertex path has $g=3,a=2,c=0$.
* At $s=2,r\ge1$, add two new vertices forming a triangle with $x$. Now $m=21r+4$, $\ell=6r+1$, $t=2$, giving $a\le11r+2$. At most one triangle vertex can be omitted, since the two new vertices have exactly their two triangle neighbors. Other omissions form a feasible set on the old graph with $x$ retained, so $q\le6r+1$. Therefore $g-a\ge r+1$, and $c=3r+1$.
* At $s\ge3$, attach a new vertex $y$ to $x$ and $s-1$ new leaves to $y$. Then $m=21r+s+1$, $\ell=6r+s$, and $x$ is the sole degree-two vertex, since $y$ has degree $s$. We obtain $3a\le33r+3s+2$, hence $a\le11r+s$. We cannot omit both $x$ and $y$. New leaves cannot be omitted. As above, removing $x,y$ from the omission set leaves valid old omissions, giving $q\le6r+1$. This proves $g\ge12r+s+1$, with $c=3r$.

The rank envelope $g-a\le1+\lfloor c/3\rfloor$ now forces equality in every construction. These constructions and the obstructions give Theorem 2. Maximizing $1+r$ over its allowed $r$ yields Theorem 1: the largest trial $r=\lfloor(n-2)/18\rfloor$ fails only when positive and $n=18r+3$, and then $r-1$ works.

---

## Part II. Earlier auxiliary estimates and the extremal chain

The proof below is reproduced from the earlier OrderGap argument in this research program. Section and lemma numbering in this part is local to it.

Let $G$ be a finite connected simple graph, $n\ge2$ its order, $m$ its size, $c=m+1-n$ its cycle rank, $g=\gamma_2(G)$ the smallest size of a set meeting each **outside** vertex's open neighborhood at least twice, and $a=a(G)$ the largest number of entries of its degree multiset with sum at most $m$. Write $q=n-g$.

**Main theorem.** For every integer $r\ge0$, a gap $g-a\ge r+1$ requires

$$n\ge 18r+2,\qquad m\ge21r+1,\qquad c\ge3r.$$

One connected graph attains all three minima at once, with $g=12r+2$ and $a=11r+1$. Equivalently, a graph achieving this gap with budgets $n\le N$, $m\le M$, $c\le C$ exists if and only if $18r+2\le N$, $21r+1\le M$, $3r\le C$. For $N\ge2$, $M\ge1$ and $C\ge0$ the following convenient reader's form is an immediate corollary of the proved equivalence, not a separate Lean declaration:

$$\max(g-a)=1+\min\left(\left\lfloor\frac{N-2}{18}\right\rfloor,\left\lfloor\frac{M-1}{21}\right\rfloor,\left\lfloor\frac C3\right\rfloor\right).$$

We prove the new order envelope $18(g-a)\le n+16$ here. The rank bound and square family proved earlier in this research are reproduced in the appendix, including the low-cutoff case. Combining them proves the theorem since $m=n-1+c$. Without the edge and rank budgets, the maximum ranges over **orders at most $N$**, not necessarily exactly $N$.

For comparison, the family $G(t;1,\ldots,1)$ of Yue et al. has $n=7t+1,m=8t$ and gap $\lceil t/3\rceil$ for $t\ge4$. For $r\ge1$ the first member of that particular family attaining a gap of at least $r+1$ has $t=3r+1$, $n=21r+8$, $m=24r+8$. The improvement is not the first unbounded example. See [source notes](SOURCES.md).

## 1. Reduction to local packing

If $g\le a+1$ the bound holds, so assume otherwise. Let $d$ be the largest degree in a smallest-sum $(a+1)$-set. By the low-cutoff argument in the appendix, $d\ge3$, and the sum there is at least $m+1$. With $E_d=\sum_v(\deg v-d)_+$, the degree sum identity yields

$$d(g-a-1)\le m-dq-E_d-1.$$

Thus the sufficient target for each $d\ge3$ is

$$18m-18E_d-dn-18dq\le 18-2d.\tag{1}$$

For $d\ge9$ let $h,t$ count vertices of degrees at least three and exactly two, respectively. A maximum cut among the $h$ vertices allows each side separately to be omitted (same-side degree at most half the induced degree, hence at most $\deg(v)-2$). Thus $h\le2q$. The degree-two induced graph is a forest of paths, because $h>0$ and the original graph is connected. One class of its bipartition can be omitted, so $t\le2q$. The per-vertex contributions to $18m-18E_d-dn$ are $9k-18(k-d)_+-d$ at degree $k$, at most zero for a leaf, at most $9$ for degree two and at most $8d$ otherwise. Their sum is at most $(16d+18)q\le18dq+18-2d$ since $q\ge1$.

For the other cases use a graph $H$ with integer labels $k_v\ge \deg_H(v)$ and $k_v\ge0$. Write $D_v=\deg_H(v)$. A packing is a set $U$ for which every $v\in U$ has at most $k_v-2$ neighbors in $U$; labels below two forbid selection. Write $p$ for the maximum size. When $H=G$ and $k_v=\deg_G(v)$, $p=q$. Labels are retained when vertices are simply discarded, not recomputed.

## 2. The critical cap three

Put $w(k)=4,9,14$ for $k\le1,k=2,k\ge3$, respectively. We prove, for connected nonempty $H$,

$$F=\sum_v w(k_v)-4e(H)-18p\le4.\tag{2}$$

Indeed $3w(k)\ge15k-3-18(k-3)_+$ for every $k$, so (2) gives (1) at $d=3$. Induct on order. A singleton is direct. After removing a vertex set, each residual component contributes at most four; the optimum is additive between components.

**Bridges.** For a smaller connected instance, if $x$ belongs to every maximum packing then deleting $x$ lowers $p$ by exactly one. Applying induction to the remaining components (at most $D_x$) gives $F\le w(k_x)-18\le-4$, and at most $-9$ for a label-two vertex. Moreover if $x$ is forced and $F\ge-7$, its label is at least three and some maximum packing contains it without any selected neighbor. Indeed the number of components after deleting it must be exactly $D_x$ (one fewer costs four more). Each component therefore has just one neighbor of $x$, and has potential at least one, since the total shortfall from four is at most three. The forced-vertex bound just proved, applied inside each component, lets us avoid each such neighbor while retaining its optimum. Reinsert $x$.

Split along a bridge. If the component optima combine without loss, (2) follows from $4+4-4$. Otherwise the loss is exactly one, since dropping one endpoint suffices; both endpoints are forced on their sides. If either side has $F\le-8$, the total is at most $-8-4-4+18=2$. Otherwise combine the optima with isolated selected endpoints as just proved. Both labels are at least three, so adding the bridge causes no conflict, a contradiction.

**Bridgeless remainder.** Now all ambient degrees are at least two. If $S$ is any nonempty set and $b$ edges leave it, the number of components left is at most $b/2$ because each needs at least two incident crossing edges. Thus the charge for deleting $S$, net of all component allowances, is at least $4e(H[S])+2b=2\sum_{v\in S} D_v$. In particular, upon specifying a feasible choice of $j$ vertices from $S$ and reducing the labels outside $S$ by their numbers of chosen neighbors (so that any remaining packing extends), we have

$$F\le \sum_{v\in S}(w(k_v)-2D_v)-18j+5b_*,$$

where $b_*$ counts crossings from the chosen vertices. This uses at most five units per decrement of a label. If all crossings from chosen vertices lead only to forbidden choices already discarded, there is no decrement cost.

* Suppose $t$ has label two and neighbors $x,y$. Delete all three, selecting just $t$. The right side is at most $37-2(2+D_x+D_y)-18$, which is at most four if $D_x+D_y\ge6$. More precisely if either neighbor has label two subtract another five (even the bound $32-12-18=2$ suffices), and if either has degree greater than two the cost improves. **Use the rounded component estimate here:** $e(H[S])+b/2=(2+D_x+D_y)/2$ and $b$ is an integer; for $D_x+D_y\ge5$, rounding the charge to the next multiple of four gives at least 16, enough. If both degrees are two and both labels are at least three, select $x,y$ instead, omitting $t$ from the packing. Each selected vertex has the unselected neighbor $t$, so it can safely see its other neighbor selected. There are at most two crossings from them. The right side is at most $37-12-36+10=-1$.
* With no label-two vertex left, all labels are at least three. If two adjacent vertices $x,y$ have degree two, select both, discarding the other neighbor of each. The removed set has at most four vertices, no crossing from a chosen vertex, so the bound is at most $10\cdot4-36=4$.
* Otherwise the $u$ degree-two vertices are independent and may be selected together. Also a maximum cut gives $2p\ge |H|$. Since $2e(H)\ge3|H|-u$, we get $F\le8|H|+2u-18p\le0$ by these two estimates.

This proves (2).

## 3. The intermediate caps four through eight

Fix $4\le d\le8$. Write

$$A(k)=(18-d)k-d-18(k-d)_+,\quad B=18d,\quad C=18-2d,\quad R=18-d.$$

Thus $A(d)=d(17-d)$ is the maximum weight, $A(1)=C$, $A(2)=36-3d$, and lowering a label by one costs at most $R$. We prove the stronger additive estimate

$$\Phi=\sum_v A(k_v)-Ce(H)-Bp\le0\tag{3}$$

for arbitrary $H$ (even disconnected), with labels $k_v\ge\max(2,D_v)$. To apply it to $G$ at order at least three, remove all original leaves. Their $A(1)$ contributions cancel the costs of their incident edges exactly, since no two leaves are adjacent. No leaf can be in a packing. The surviving labels are original degrees. Since $\sum\deg_G(v)=2m$, (3) yields (1). Order two is direct.

Use induction, empty case immediate. A reduction deletes a set $S$, selecting $J\subseteq S$ for the packing. The selected vertices must tolerate all possible additional neighbors left by the reduction. Each external vertex loses $h_v$ label units for its selected neighbors, so the invariant $D\le k$ is maintained. Remove as forbidden any vertex with remaining label below two. The formal proof equivalently assigns these vertices zero weight and allows deleting them subsequently. Lost weight is at most $Rh_v$, plus at most $C$ in the forbidden case, and this extra only when $h_v=k_v-1$. Indeed $A(k_v)\le Rk_v-d$. Any additional edges removed, not yet charged to $S$, earn $C$ apiece and each edge must be counted only once. Hence if the sum of the removed weights and label losses, less $C$ per removed edge and $B$ per selected vertex, is nonpositive, the induction closes.

**Small degrees and free selections.**

* An isolated vertex is selectable. For a degree-one vertex of label two, select it and discard its neighbor; $A(2)+A(d)\le B+C$. For degree one and label at least three, select it, downgrading its neighbor and deleting that neighbor if forbidden. The cost is at most $A(d)+R+C-C-B\le0$.
* Hence assume minimum degree at least two. Two adjacent label-two vertices allow selection of one while discarding both neighbors. At least three edges disappear and $2A(2)+A(d)\le B+3C$. We may therefore assume label-two vertices are independent.
* If $k\ge D+2$, select that vertex and downgrade all $D$ neighbors. Newly forbidden vertices have label two and degree two. Their other edges are distinct by independence and recover their $C$ surcharges. Thus the net is at most $A(k)+dD-B\le0$, using $A(k)\le d(17-k)$ and $D\le k-2$.

**A remaining label-two vertex.** Now each label equals its degree or exceeds it by one. Let $t$ have label two and neighbors $x,y$. Select $t$, discarding both neighbors. At least $D_x+D_y-1$ edges are removed; if $x,y$ are nonadjacent at least $D_x+D_y$. The worst value of $A(k)-C D$ occurs at $k=d,D=d-1$. Thus the cost is at most

$$A(2)+2A(d)-B-C(2d-3),$$

which for $d=4,5,6,7,8$ is respectively $6,-5,-12,-15,-14$. At $d=4$ nonadjacency saves 10. So does any neighbor with $D=k$, while $k>4$ saves at least 14. In the only remaining case the neighbors are adjacent, $D_i=k_i-1\le3$ for both, and both labels are at least three. Discard $t$ and select both neighbors instead. Each has an unselected neighbor and hence is safe. There are at most two crossing edges. A crude label cost of $R+C=24$ per crossing and at least three removed edges suffice:
$24+2\cdot52-2\cdot72+2\cdot24-3\cdot10=2$.
If a crossing occurs, at least four edges are removed, giving strict slack. If none occurs the label cost is zero, also sufficient.

**The residual near-cubic case.** All labels are now at least three. Each side of a maximum cut is a packing, so $2p\ge |H|$. Write $L_v=A(k_v)-(9-d)D_v-9d$; thus $\Phi\le\sum_vL_v$. At $D=k-1$, this expression is $9-2d-9|k-d|$ and at $D=k$ it is even smaller by $9-d$. This settles all $d\ge5$.

For $d=4$ write $X=\{v:k_v=4,D_v=3\}$. Each such vertex contributes one. Every other vertex contributes at most $-D_v$, and a vertex of label three contributes at most $-4D_v$ (the two values are $-8$ and $-13$). Hence if the sum is positive there is a center $x\in X$ all three of whose neighbors are in $X$, such that no label-three vertex has **even one** neighbor in $N(x)$. Indeed exclude centers next to a non-$X$ vertex, charging at most $D_v$ to each such vertex. Each label-three vertex $y$ can invalidate at most $3D_y$ additional centers via neighbors in $X$: each such neighbor has degree three. This is within its extra deficit.

Select the three neighbors of $x$ and discard $x$ (keep it in the original dominating set, not in the packing or the recursive graph). They are safe since they all miss $x$. If $u$ edges lie inside the three selected vertices, then $9-u$ edges are removed immediately and $6-2u$ crossings require label changes. Ignoring the exceptional surcharges, the net cost is at most

$$4\cdot52 + 14(6-2u)-10(9-u)-3\cdot72=-14-18u.$$

An external surcharge requires $k=4,h=3$ since label three was excluded by the choice of center. One such surcharge is harmless. Two imply $u=0$ and all six crossings go to those two vertices. If either has degree four, its extra edge is removed as well, paying for one surcharge. Even when the two vertices share that extra edge, it is counted only once, which suffices. Otherwise the six vertices form an isolated $K_{3,3}$. Select two vertices from each side, deleting that component. They have exactly two selected neighbors each, and $6\cdot52-9\cdot10-4\cdot72<0$.

This proves (3), hence (1) for the remaining caps and the claimed maximum.


## Appendix. Rank estimate and construction

This appendix gives the ingredients from the earlier rank-wise result needed above. In addition to the notation above, $\ell$ denotes the number of leaves. **Theorem R** here denotes the rank bound $\max_{m+1-n=c}(g-a)=1+\lfloor c/3\rfloor$ for $c\ge0$.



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

### Connecting degrees to the annihilation budget

**Lemma 4 (high cutoff).** If $S$ has $a+1$ vertices, with degrees at most $d$ on $S$ and at least $d$ outside $S$, and $d\ge3$, then $d(g-a-1)\le c$.

*Proof.* The degree sum $s$ of $S$ is at least $m+1$ by the definition of $a$. By double counting,

$$\sum_v(\deg(v)-d)_+ +d(n-a-1)+s = 2m.$$

Substituting in Lemma 2 yields the assertion.

*Upper bound in Theorem R.* At $n=2$ the graph is a single edge, with $g=2,a=1$. For $n>2$, suppose $g>a+1$; in particular $a+1<n$. Choose $S$ as a lowest-degree prefix of size $a+1$. Its sum exceeds $m$. If its maximum degree is at most two, it must include all leaves: otherwise its entries are all ones with sum no more than $\ell\le m$ (distinct leaves have distinct incident edges at this order). Then $s=2(a+1)-\ell>m$, contradicting Lemma 3 under $g>a+1$. In the remaining case invoke Lemma 4 at its maximum degree $d\ge3$, giving $3(g-a-1)\le c$.

### Sharpness

For positive $c$, arrange $c$ disjoint squares in a chain. In each square distinguish two opposite ports. Join the outgoing port of each square to the incoming port of the next by one bridge. Attach one leaf at each nonport and one at each exposed port at the two ends. At $c=0$ use a single edge.

The result has $4c$ degree-three vertices and $2c+2$ leaves, so $n=6c+2$ and $m=7c+1$. All leaves have to be selected. Every square needs two of its own vertices: if at most one is selected, an omitted vertex has both its cycle neighbors omitted, and can see at most one selected neighbor. Thus $g\ge4c+2$; equality follows by choosing opposite vertices on every square together with all leaves. Any annihilation submultiset has at most $2c+2$ ones and otherwise threes, so $3a\le m+2(2c+2)=11c+5$. Therefore

$$g-a\ge 4c+2-\lfloor(11c+5)/3\rfloor=1+\lfloor c/3\rfloor.$$

The upper bound forces equality, including $a=\lfloor(11c+5)/3\rfloor$. The formal proof derives both individual equalities by squeezing the lower and upper estimates, rather than requiring a separate explicit selected set.


This completes the joint lower bounds and witness. See the [Lean proof map](README.md) and the [verification record](VERIFICATION.md).
