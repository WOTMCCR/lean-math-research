# Sharp order of growth for 2-domination in triangle-distinct graphs

**Private research manuscript • 13 December 2026**  
Research directed by CCR (WOTMCCR); mathematical argument, formalization, experiments and manuscript by an autonomous AI research agent. An independent agent checked the core. No human peer review or certification of priority is implied.

## 1. Claim and scope

Let $G$ be a finite simple undirected graph, $n=|V(G)|$. A set $D$ is 2-dominating if every vertex **outside** $D$ has at least two distinct neighbours in $D$. Write $g=\gamma_2(G)$ for its least possible cardinality. Let $\tau(x)$ be the number of unordered triangles containing $x$, $T=\{\tau(x):x\in V(G)\}$ and $t=|T|$. Zero belongs to $T$ precisely if some vertex is in no triangle. A graph is triangle-distinct if $\tau$ is injective. For $n\ge1621$, let $F(n)$ be the maximum of $g$ over **connected** triangle-distinct graphs on $n$ vertices.

**Theorem.** For every finite simple graph,
$$
 (g+t-n)_+^3\le125t^2,\qquad 8g+5t\le8n+63,
$$
where $z_+=\max(z,0)$. For every integer $n\ge1621$, there exists a connected triangle-distinct graph of order $n$ with
$$
 n^2\le625\,g^3.
$$
Consequently
$$
 625^{-1/3} n^{2/3}\le F(n)\le5n^{2/3}.
$$
The exponent remains sharp without the connectivity restriction. The formal declarations prove the integer inequalities, not a separate Landau-notation theorem. No optimal multiplicative constant or least starting order is asserted.

**Relationship to the original problem.** [Written on the Wall II, 384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether $g\le\lfloor n-t/2\rfloor$ for every connected graph of order greater than two. The second inequality above implies this when $t\ge60$ or when $t\ge56$ is even. It does not dispose of all smaller spectra. The sharp-growth question is our distinct extremal question motivated by that catalogue entry. The order-of-growth result does **not** solve the unrestricted catalogue problem.

## 2. Packing the failure probabilities

Put $q=n-g$, the maximum size of a set $U$ such that every member has two neighbours outside $U$. Fix a real $v\ge2$ and put $p=1-1/v$. Independently mark each vertex with probability $p$, then place a marked vertex in $U$ only if it has at least two unmarked neighbours. This is feasible because none of those neighbours enters $U$. This sampling-and-repair device for domination is known; see Gagarin, Poghosyan and Zverovich [1].

A vertex of degree $d$ is marked but fails the test with probability
$$
 L_d=p^d\bigl(p+d(1-p)\bigr).
$$
Indeed, either all its neighbours are marked or exactly one is unmarked. In the second case there are $d$ disjoint choices for that neighbour. Choosing a representative from each triangle count gives a set $S$ of size $t$, whence linearity of expectation implies
$$
 q\ge pt-\sum_{x\in S}L_{d(x)}.
$$
These are finite products and sums. No independence of the post-repair membership indicators is needed.

For each integer $d\ge0$, at most $1+\binom d2$ representatives have degree at most $d$: deleting $x$ from each incident triangle injects its triangle family into the unordered pairs of neighbours. Also $L_d-L_{d+1}=d p^d(1-p)^2\ge0$. Thus the worst charge comes from filling one slot at degree zero and $d-1$ new slots at each degree $d\ge2$, in this order. Formally, the sorted representative degrees are termwise at least the initial segment of this multiset, by the cumulative cardinality constraint.

For a finite evaluation set
$$
 R_j=p^j\bigl(j^2+(3v-4)(j+v-1)\bigr).
$$
This is nonnegative, and substitution of $pv=v-1$ gives $R_j-R_{j+1}=(j-1)L_j$ for $j\ge1$. Summing up to the largest degree (or using the empty bound when $S$ is empty) yields
$$
 \sum_{x\in S}L_{d(x)}\le L_0+R_1=p(3v^2-4v+2).
$$
In particular
$$
 q\ge p\bigl(t-3v^2+4v-2\bigr). \tag{1}
$$
This finite-degree charge estimate, rather than a minimum-degree hypothesis, is what makes the parameter $t$ useful.

With $v=8/3$, (1) gives $q\ge 5t/8-95/12$. Integrality gives $8q\ge5t-63$. If $t$ is even and $2q<t$, then $8q\le4t-8$, forcing $t\le55$. For odd $t$, failure forces $8q\le4t-4$ and hence $t\le59$. This proves the stated partial result.

For integer $r\ge2$, (1) also gives $r(g+t-n)\le t+3r^3$. If $t\le125$ then $(g+t-n)_+\le t$ suffices. Otherwise choose $r$ with $r^3\le t<(r+1)^3$. Here $r\ge5$ and $(r+1)^3\le2r^3$. Consequently $(g+t-n)_+\le5r^2$; cubing proves the universal bound. Setting $t=n$ proves the upper estimate on $F$.

## 3. Construction: protect low witnesses while separating every triangle count

Let $r\ge5$, let $0\le u\le30$ be an integer and choose any subset of the grid $I=\{0,\dots,r-1\}^2$. Write $\delta_{ij}$ for its indicator, and define
$$
 a_{ij}=r+2+2i+u+\delta_{ij},\qquad b_{ij}=2+j.
$$
There is one **sensor** for each pair $(i,j)$. It owns a block of $a_{ij}$ satellites and $b_{ij}$ further blocks of two satellites each. Every block induces a clique. A sensor is adjacent to precisely its own satellites; there are no edges between distinct satellite blocks.

Order the blocks by nondecreasing size, breaking ties arbitrarily. Number the satellites consecutively from 1 through $M$ in block order. Add a clique of **core** vertices $c_0,\ldots,c_M$. The satellite of rank $k$ sees just $c_0,\ldots,c_{k-1}$ among the core. This finishes the edge list. Each satellite sees $c_0$ and every sensor owns a nonempty block, so the graph is connected.

Write $B(z)=\binom z2$.

1. **Sensors.** A sensor has triangle count $B(a)+b$. Since $2\le b<a$, it lies strictly between $B(a)+1$ and $B(a+1)$. The pair $(a,b)$ determines the sensor: $b$ determines $j$, and the stride two in $a$ prevents the extra bit $\delta$ from confusing distinct $i$. Thus all sensor counts differ.
2. **Satellites.** For a block of size $s$ ending at rank $H$, the zero-based offset $i$ has count
   $$
   B(H)+(s-1)+i(H-1).\tag{2}
   $$
   At offset zero the earlier core vertices and all the other satellites of the block form a clique of size $H$. There are $s-1$ further edges from the sensor to those satellites. Passing from rank $k$ to $k+1$ replaces a peer by its twin relative to the old core neighbours and adds $c_k$; this contributes $k$ edges to earlier core vertices and $H-k-1$ to later peers. Thus each increment is $H-1$. The last count is $B(H)+(s-1)H$; the next block has size at least $s$ and first count at least $B(H+s)+(s-1)$, strictly larger. Hence all satellite counts increase strictly.
3. **No sensor–satellite collisions.** A two-satellite block has counts $B(H)+1$ and $B(H+1)$. Neither can be a sensor count. There are at least $4r^2$ satellites in these initial blocks, while $a\le3r+31\le4r^2$. Every larger block therefore has first count above all sensor counts.
4. **Core vertices.** Vertex $c_M$ has count $B(M)$. Going from $c_k$ to $c_{k-1}$ picks up exactly the satellite of rank $k$. Inside the new neighbourhood it has edges to $k-1$ core vertices and $H-k$ later peers, producing an increment of $H-1>0$. Thus core counts are distinct. All sensors lie below $B(M)$, as do satellites outside the last block: for a nonfinal block $H+s\le M$ and $B(H)+(s-1)H<B(H+s)$. In the final block, of size $s$, formula (2) becomes $B(M)+(s-1)+i(M-1)$. Since $0<s-1<M-1$, each lies strictly between successive values in the core progression $B(M)+j(M-1)$ for $0\le j\le s$; earlier core vertices have still larger counts.

This proves triangle-distinctness, including across the three classes of vertices.

**Exact 2-domination number.** The closed neighbourhoods of all sensors and $c_M$ partition the vertices. Each must meet any 2-dominating set. If each met it just once, the member in each cell would have to be its witness itself, since an unselected witness needs two members of its cell. But all sensors and $c_M$ do not 2-dominate $c_0$. Thus at least $r^2+2$ choices are required. Conversely the sensors together with $c_0,c_1$ suffice: every satellite sees its sensor and $c_0$, and every remaining core vertex sees both selected core vertices. Hence $g=r^2+2$.

## 4. No gaps in the order

With $u=0$ and all extra bits zero, the order is
$$
 N_r=r^2+2\sum_{i,j}(r+2+2i+2(2+j))+1=6r^3+9r^2+1.
$$
In general the order is $N_r+2(r^2u+w)$ where $w=\sum_{i,j}\delta_{ij}$. For any integer $n\ge N_6=1621$, choose the largest $r\ge5$ with $N_r\le n$ and the same parity as $n$. Such an $r$ exists since $N_5$ and $N_6$ have opposite parity. We have $n<N_{r+2}$, and
$$
 N_{r+2}-N_r=36r^2+108r+84\le62r^2\qquad(r\ge5).
$$
Divide $(n-N_r)/2$ by $r^2$ with quotient $u$ and remainder $w$. Then $u\le30$ and $0\le w<r^2$, so exactly $w$ grid points can receive the extra bit. This gives order exactly $n$. Finally $n<N_{r+2}\le25r^3$ for $r\ge5$, since $N_{r+2}=6r^3+45r^2+108r+85$. Thus $n^2\le625(r^2+2)^3$ as required.

## 5. References and provenance

1. [A. Gagarin, A. Poghosyan, V. Zverovich, Randomized algorithms and upper bounds for multiple domination in graphs and networks](https://doi.org/10.1016/j.dam.2011.07.004), *Discrete Applied Mathematics* 161 (2013), 604–611, [§2.3, Theorem 6 and Algorithm 2](https://uwe-repository.worktribe.com/OutputFile/934303). The sampling-and-repair technique is prior work; the problem here concerns the triangle spectrum.
2. [Z. Berikkyzy et al., Triangle-degree and triangle-distinct graphs](https://arxiv.org/abs/2308.10978), *Discrete Mathematics* 347 (2024), [113695](https://doi.org/10.1016/j.disc.2023.113695). Their Problems 9 and 10 concern regular examples and edge counts, respectively, not this two-domination extremum.
3. [E. DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), conjecture 384b. See also [the pinned upstream Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean).
4. Related results on regular triangle-distinct graphs include [Stevanović et al.](https://arxiv.org/abs/2401.10971), [Zhang](https://arxiv.org/abs/2610.08478) and [Hak et al.](https://arxiv.org/abs/2609.37978). Our construction is not regular.

The search for related work included triangle-distinct, K3-irregular and triangle-degree terminology paired with 2-domination, domination and extremal growth, as well as the original catalogue, formalized question and public registry. No exact antecedent was identified in this bounded search. That is not evidence of exclusive priority. The metadata's original-proof field describes the origin of this manuscript, not a historical claim.
