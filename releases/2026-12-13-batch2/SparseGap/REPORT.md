# Comparing 2-domination and annihilation on sparse graphs with nearly linear girth

**Abstract.** The yes/no test g≤a+1 is NP-complete and g=a+1 is DP-complete for connected bipartite graphs whose degrees are all one or three. For every fixed rational 0<ε<1 we can further impose girth at least U^(1−ε), where U is the output order. The first test remains NP-complete even with planarity imposed. Within each of the two reductions the full target degree list can depend only on the input order. These are consequences of a finite reduction which calibrates the number of leaves, the dissociation number and the annihilation budget simultaneously.

Here g is ordinary 2-domination: a set works when each vertex **outside** the set has at least two neighbors in it. Annihilation a is the largest number of entries of the degree list one can buy with a budget of the edge count, so take a longest affordable prefix in increasing order. All graphs are finite, simple and undirected. Girth is shortest cycle length, or infinity for a forest.

This is a recognition obstacle for the general problems of [Yue et al.](SOURCES.md), not a structural classification. It is separate from the bounded-radius construction: no claim that both restrictions hold at once is intended.

## Theorem 1. Finite reduction

Take a nonempty finite simple input graph with n vertices and m listed, arbitrarily
oriented edges. More generally one may list the same underlying edge more than once;
m counts listed occurrences. Fix integers R ≥ 1, t ≥ 0. Write K = Rm, L = 6K+2,
H = 6R+4. Build a core J:

* Replace each input vertex by a path on L vertices, numbered **0 to L−1**.
  For edge j from u to v (j from 0 to m−1), insert one edge between position
  6Rj+4 on u and position 6Rj+1 on v. These ends are distinct and private.
* Add t disjoint H-cycles numbered from 0, each with positions 0 to H−1. Connect
  position 0 of a specified root path to position 3 of cycle 0 if present.
  From each cycle to the next insert one edge from position 0 to position 3.

A dissociation set is a vertex subset inducing maximum degree at most one. The extra edges form a matching and go between even and odd positions; the core is
bipartite and subcubic, connected if the input is. Its order N, size M, and maximum
dissociation number D are
```
N = n(6K+2)+t(6R+4),   M = n(6K+1)+m+t(6R+5),
D = n(4K+1)+α+t(4R+2).
```

To prove the last assertion, use the word of a dissociation set. No three
consecutive positions can be selected. A path has capacity 4K+2: partition into
2K triples and the final pair. More importantly, for every pair (3i,3i+1), the
positions on both sides split into triples. Thus **each** such pair is selected
in a full path. Every original-edge port is the second vertex of one such pair, hence already
paired internally. Two full paths cannot correspond to adjacent input vertices.
A cycle has capacity 4R+2: the linear bound is 4R+3, but equality forces the
first and last vertices selected (delete either, then partition into triples).
The second and penultimate are therefore absent and the remaining 6R positions
contribute at most 4R. For the reverse direction use (110)^(2K)11 on paths in
an independent set, (101)^(2K)10 on other paths, and (011)^(2R+1)0 on cycles.
Here words are zero-based. Thus the low word omits every position 1 modulo 3; the cycle word omits both bridge
ports. This gives the claimed optimum.

Complete J to G by giving each core vertex v precisely 3−deg_J(v) new private
leaves. With ℓ=3N−2M, the degrees are N threes, ℓ ones. All leaves must belong
to every 2-dominating set; a set of core vertices can be omitted exactly when
it is a dissociation set. The least degrees and edge budget ℓ+M thus give
```
g(G) = ℓ+N−D,             a(G) = ℓ+⌊M/3⌋,
3(N−D)−M = 2n−m+t−3α.
```
For the exact transfer choose 2n+t = 3k+m+3. Then **g(G)+α = a(G)+1+k**.
In particular g≤a+1 iff α≥k, and g=a+1 iff α=k.


These are **SparseGap.capacity**, **transfer** and **recognition**. For the upper bound on dissociation, note explicitly that the size of the middle pair in a path split cannot exceed two; if the total reaches capacity the pair must achieve two. This applies even at the ends. In the cycle bound, deleting the two selected adjacent end positions and their two necessarily omitted inner neighbors leaves 6R positions, giving at most 4R+2, a contradiction to 4R+3. The indicated low word has 4K+1 ones, with no run of three. On every listed edge at least one endpoint is in a low path and so is omitted in the witness. Every ring bridge has an omitted end as well. These observations also cover m=0 and t=0.

## Theorem 2. Geometry and degree list

All internal edges join opposite parities. Each extra edge uses one even and one odd position, and each position has at most one such edge. Distinct input occurrences have private endpoints regardless of repeated incidence. The core is connected whenever the graph supported by the list is connected. Attaching leaves preserves this and bipartiteness. The order U=N+ℓ, size M+ℓ and the multiplicities of degrees one and three depend only on (n,m,R,t). In particular the incidence list and root can vary. This is **SparseGap.shape** and **common_profile**.

Every nonempty induced subgraph of minimum degree at least two has at least 6R−2 vertices (**SparseGap.girth**), hence so does every cycle. Such an induced subgraph uses no added leaves. If it uses a ring, choose the last ring it meets. Only position 3 on that ring can have an external neighbor in the subgraph. A gap would leave a nonempty linear run of selected ring vertices, impossible: a singleton lacks two neighbors and both ends of a longer run would need external links. The whole ring must be present. Without rings, a nonempty run in a path likewise needs two distinct external ports. They belong to distinct occurrences since the input has no loops. The positions are separated by at least 6R−3 and so the run has at least 6R−2 vertices.

## Consequence 1. Two calibrated decision reductions

All further complexity and source-normalization arguments are ordinary mathematical deductions from these finite claims. We use CLIQUE (ω≥r) and EXACT CLIQUE (ω=r) for thresholds 0≤r≤n₀ on graphs with n₀≥1 listed vertices. This restriction is harmless: out-of-range thresholds and empty graphs are immediately decided and map to constant-size yes or no instances.

First join a clique of n₀−r new vertices to the whole graph. Then add r isolates. The order is now 2n₀ and the clique number is ω+n₀−r, as the previous maximum was at least one. Complement and add one universal vertex. This connects the graph without changing its independence number α=ω+n₀−r. Now n=2n₀+1. Repeat one edge of the list until m=n(n−1)/2. This changes no independent set. Take k=n₀ and t=3k+m+3−2n=m−n₀+1>0. We obtain

**g+ω = a+1+r**,

simultaneously preserving the threshold and exact tests. The degree profile depends only on n₀ once the stride is fixed by size. This is a property of images of the map, not a claim of NP-completeness at one fixed finite degree list.

For membership, a is obtained by sorting; threshold feasibility has a subset certificate. Equality is the intersection of g≤a+1 with the complement of g≤a, giving membership in DP, the intersection class of an NP language and a coNP language. The graph restrictions can themselves be checked in polynomial time, by degrees, breadth-first search, and when relevant a planarity test. See [sources](SOURCES.md) for the classical hardness results.

## Consequence 2. The planar threshold case

The threshold test remains NP-complete with planarity imposed. Start with
planar subcubic vertex cover, equivalently independent set. To connect
components at a known cost, select an outer edge of each nonsingleton
component and subdivide it by four new vertices: two successive
two-subdivisions, each increasing α by one. Indeed the inserted pair contributes
at most one, and if both old endpoints are taken then neither new vertex is
available; dropping one old endpoint pays for the violation. Conversely any
old independent set extends by one. Place up to two separate paths x–a–b at
distinct new internal vertices x (a singleton component can host both at its
only vertex). Join consecutive components in a chain by a–a edges, each a
used once. Each appended pair adds exactly one via b; the bridges do not change
this. The construction fits in the outer faces, with all degrees at most three.
After adding the known increases to the threshold one can therefore start from connected planar subcubic graphs. Order one and invalid thresholds can again be handled by fixed yes and no instances.

For the order-only claim start from such a graph with b≥2 vertices and threshold h∈[0,b]. Let q=b+1 and p=b−h. Subdivide one edge twice, increasing independence by one. Use one of its new degree-two vertices as the site for a comb: connect it to x₁ of a new path x₁,…,x_q. At each xᵢ add an adjacent yᵢ, and connect yᵢ to the middle of a fresh three-vertex path. In exactly q−p of these paths, join its ends to make a triangle. Finally give x_q a two-vertex tail x_q–a′–b′.

Besides the subdivision, the increase in independence number is 2q+p+1. Each xᵢ,yᵢ pair gives at most one, each triangle at most one and each untouched three-vertex path at most two, plus at most one from the tail. All these maxima are simultaneous by taking yᵢ, avoiding the middle vertices, and using b′. We now have n=b+2+5q+2 and comparison threshold k=h+1+2q+p+1=3q+1. The input is planar, connected and subcubic. Repeat the last tail edge a′b′ until m=2n. Take t=3k+3. Thus the resulting profile depends only on b, not h or the plane graph.

For planarity of the board, put each path in a small disk replacing the corresponding vertex. Up to three single attachments can always occur in the required cyclic order by choosing orientation and starting point on the boundary. At the special tail, a′ has only one other distinct neighbor and b′ has none. Place their paths parallel in a small terminal region and draw all copies of a′b′ in order, matching the two ordered lists of slots; there is no crossing. The bridge from the root endpoint to the chain of cycles fits in a sufficiently small incident face sector. Leaves fit locally. Thus planarity is preserved here even in the presence of the designated repeated edge. No planar DP-hardness result is asserted.

## Consequence 3. Girth bound as a function of the output size

For fixed positive R the map is of polynomial size. To ensure a fixed girth bound B choose 6R−2≥B. More strongly, fix any positive integer d. Put A=4(6nm+2n+10t) and choose R=A^d. Then

**U ≤ 4N ≤ AR = A^(d+1)**,

where U is the completed order, by ℓ≤3N and R≥1. Thus the girth is at least 6R−2≥R≥U^(d/(d+1)). Given fixed rational ε∈(0,1), choose fixed d with d/(d+1)≥1−ε. This stride is still polynomial in the explicitly listed source size and depends only on the normalized dimensions. The girth restriction is polynomial-time testable by BFS and integer powering. This proves all stated completeness claims. No linear-girth claim at ε=0 follows.

The [proof sources](Solution.lean) formalize both finite theorems for every input board, not planarity, the source reductions, complexity classes or fractional powers. The [example encoder](scripts/transform.py) takes R as input so the very large guaranteed sizes need not be instantiated. [Validation and limits](VERIFICATION.md) distinguish actual checks and the remaining protected preflight.
