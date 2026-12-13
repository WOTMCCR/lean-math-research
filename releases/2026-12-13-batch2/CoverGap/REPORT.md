# A high-girth lift hides both 2-domination comparisons from color refinement

**Abstract.** Fix rational 0<ε<1. On connected bipartite graphs of order U, degree set contained in {1,3} and girth at least U^(1−ε), comparing ordinary 2-domination g with annihilation a has the following behavior:

* Deciding g≤a+1 is NP-complete; deciding g=a+1 is DP-complete.
* A single reduction preserves both answers. All outputs for the same nonzero source order and admissible thresholds have the **same state histograms at every round under every anonymous multiset update**.
* For infinitely many U, there exist Ω(U^ε) consecutive values of g−a in one such indistinguishability class. For arbitrary fixed girth the corresponding range can have linear length.

The finite kernel of the argument is an exact transformation of a graph presented by fixed-point-free permutations. Changing only the permutations preserves all local update statistics while transporting the full independence number. The complexity and growth deductions and the two explicit choices of input family are ordinary mathematical consequences. [Source context](SOURCES.md) and [verification status](VERIFICATION.md) distinguish these claims.

We use finite simple undirected graphs. A 2-dominating set D must give two neighbors in D to every vertex **outside** D; g is the minimum size. The annihilation number a is the maximum number of degree entries whose sum does not exceed the edge count; equivalently, take a longest affordable prefix of the sorted degrees. Girth is the shortest cycle length, or infinity for forests.

An anonymous state procedure starts every vertex with a common state. In round i+1, a vertex updates from i, its previous state and the entire **multiset** of its neighbors' previous states, using one common function. We compare the entire multiset of vertex states after every round. The alphabet and update rule are unrestricted; an arbitrarily deep injective color refinement is a special case. A common class below means equality for **every** such procedure and **every** round. It does not mean that a more powerful algorithm is unable to distinguish the graphs.

## Theorem 1. Exact finite transfer

Choose integers n,d,R≥1 and d permutations πⱼ of n sheets, each without fixed points. The source X is the simple graph obtained by joining every x to πⱼ(x). Its independence number is α. Distinct layers may coincide; the orientations and repetitions do not change independence. Put

    m = nd,       t = n(d−1),       K = 2Rd,
    L = 6K+2,    H = 6R+4.

All positions are zero-based. The core J is as follows.

* Replace each sheet x by a path on L vertices. For j=0,…,d−1, join position **12Rj+4** of x to position **12Rj+6R+1** of πⱼ(x).
* For each x attach d−1 disjoint rings of H vertices. The ring indexed by b=0,…,d−2 joins its position 3 by one edge to position **6b** of x's path.

Both orientations of a transposition occupy different slots, not parallel edges. For each path the outgoing slots and incoming slots occur once each, since each layer is a permutation. The two kinds are of opposite parity and both 1 modulo 3. The bridge slots are 0 modulo 3, even, distinct, and within the path. A ring has only one bridge. Thus the noninternal edges form a matching. Internal edges and all added edges join opposite parities, so J is bipartite, of maximum degree at most three, and connected if X is. Complete J to G by attaching exactly 3−deg_J(v) private leaves at every core vertex v. These operations preserve connectivity and bipartiteness.

Write N,M,D for the order, size and dissociation number of J, where a dissociation set induces maximum degree at most one. Then

    N = n(6K+2)+t(6R+4),
    M = n(6K+1)+m+t(6R+5),
    D = n(4K+1)+t(4R+2)+α.

The first two formulas count internal edges, m inter-path edges and t bridges separately. To prove the third, record membership by a binary word. No three consecutive positions can all belong to a dissociation set. On a path there are 2K triples and two final positions, so its capacity is 4K+2. More strongly, for any 0≤i≤2K, the positions strictly before and strictly after the pair (3i,3i+1) partition into triples. At capacity both positions must belong to the set. Therefore each inter-path slot is selected and already paired internally on a full path. No two adjacent sheets can have full paths, hence there are at most α such paths.

The cyclic capacity is at most 4R+2 by summing the constraint of at most two over all H cyclic triples: three times the selected count is at most 2H. For attainability choose a maximum independent set of sheets. Use the words

    full path       (110)^(2K) 11
    other path      (101)^(2K) 10
    ring            (011)^(2R+1) 0.

The second word misses all inter-path slots; the ring word misses position 3. Thus no external edge has both ends selected. The displayed words have 4K+2, 4K+1 and 4R+2 ones, respectively, with no forbidden run. This proves the exact formula.

Let ℓ=3N−2M be the number of new leaves. The output has U=N+ℓ vertices, M+ℓ edges and precisely N threes and ℓ ones in its degree list. Every leaf is obligatory. Among core vertices a set may be omitted exactly when it is a dissociation set: a vertex of degree three outside D must have at most one omitted neighbor. The degree budget gives a=ℓ+⌊M/3⌋ since M≤3N/2. Hence

    g = ℓ+N−D,                  a = ℓ+⌊M/3⌋,
    3(N−D)−M = 2n−m+t−3α = n−3α,
    g−a = ⌈n/3⌉−α.

In particular for n=3k+3 one has **g+α=a+1+k**, with g≤a+1 equivalent to α≥k, and g=a+1 equivalent to α=k. This proof includes d=1, when there are no rings. The Lean endpoints **CoverGap.capacity**, **transfer**, **recognition** and **shape** give the finite assertions, using addition to avoid truncated natural subtraction. The general ceiling identity is an algebraic restatement of transfer.

## Theorem 2. All-round invariance

Replace the d fixed-point-free permutations by any others on the same sheets. Group corresponding path positions across all sheets into cells. Group ring position i in local ring b across all sheets into another cell for each b,i. Each such core cell has size n. For each core cell group its pendant vertices by their parent cell, discarding empty classes.

The path and ring neighbors have cell indices independent of the sheet. Every inter-path port has exactly one partner: by the layer permutation at an outgoing port and by its inverse at an incoming port. The index of the partner's position is fixed. Bridges and pendant counts depend only on position. This is a common equitable partition: each vertex sees the same multiplicity of every neighboring cell before and after rewiring, with the same global cell sizes. The uniform state is initially constant within corresponding cells. The induction step reads the same state and neighbor multiset in both graphs. Thus the entire state histograms agree at every round. This is **CoverGap.indistinguishable**.

A useful stronger picture is to separate different leaf indices at the same parent position. Then there are n vertices in each nonempty cell and adjacencies between corresponding positions are perfect matchings, giving genuine covers of one common position graph. This is a description of the construction; the Lean statement is the direct equality of message histograms.

The construction also yields equal homomorphism counts **from every finite tree**. Root the tree. For each possible image cell of the root, multiply over the child subtrees their sums of possible continuation counts against the neighbor multiplicities of that cell. Induction makes this independent of the specific root image, and a final sum against cell sizes gives the total. The two graphs are fractionally isomorphic as well: use the matrix with entries 1/|C| between corresponding cells C and 0 elsewhere, omitting empty cells. It is doubly stochastic and intertwines the two adjacency matrices because the total edge counts between cells are balanced. These are classical consequences of color refinement, not new equivalence theorems; see [the sources](SOURCES.md).

These conclusions apply to an anonymous message-passing network with permutation-invariant readout and identical initial features, or features determined by common cell information. In particular degrees can be obtained in one round. They do **not** give a lower bound against arbitrary algorithms, unique identifiers, random per-vertex features, nonlocal positional encodings, higher-order tuple updates or a readout with access to the adjacency matrix. The Lean predicate uses exactly a uniform initial state; the compatible-feature version follows by the same cell induction.

## Theorem 3. Girth

Every nonempty induced subgraph of G with minimum degree at least two has at least **6R−2 vertices**. In particular a cycle's vertex set meets that condition even when there are chords. No pendant vertex may occur. If a ring occurs, it must occur in full: a nonempty proper consecutive run has endpoints needing outside neighbors, whereas only one position has a bridge. A singleton run cannot have the required degree either. A full ring already suffices.

Otherwise take a maximal run on a participating path. It is not a singleton. Each end must use an inter-path edge, since no ring is present. The two types of possible positions, 12Rj+4 and 12Rj+6R+1, have minimum separation 6R−3 along a path: successive gaps alternate 6R−3 and 6R+3. The run therefore has at least 6R−2 vertices. This proves **CoverGap.girth**.

## Corollary A. Two decisions hidden in the same class

Given a graph on n₀≥1 listed vertices with maximum clique size ω and target 0≤r≤n₀, perform the following preprocessing.

1. Add n₀−r universal vertices forming a clique, then r isolates. This graph has order 2n₀ and clique number ω+n₀−r since the existing nonempty graph has clique number at least one.
2. Complement, add n₀−1 more isolates, and add one universal vertex. The resulting graph Y is connected, of order 3n₀ and independence number ω+2n₀−r−1. Adding the last vertex cannot raise the optimum because the preceding optimum is at least one.
3. Replace each vertex by a pair of **adjacent** twins and each edge by all four edges between its pairs. Then X has n=6n₀ vertices and the same independence number, since at most one twin can be chosen, and any independent set of Y lifts by choosing one copy per member.
4. Present X by d=1+2·binom(3n₀,2) perfect-matching layers, each interpreted as an involution. First pair all twins. For every possible unordered pair of vertices of Y, add two layers. If it is an edge, take respectively the straight and crossed matchings between the two twin pairs, pairing twins everywhere else. If absent, use two copies of the all-twins matching. The union is exactly X.

Take k=2n₀−1. Theorem 1 gives **g+ω=a+1+r**. Theorem 2 applies to every input at this order with common layout and stride, even if the source threshold changes. The resulting graphs have common order, size, degree multiset and annihilation number. X is connected, so every G is connected. There is no planarity assertion here: already n₀=1 and r=1 give X=K₆, a minor of the output obtained by removing rings and leaves and contracting the paths.

For size and girth choose any fixed rational ε=p/q with 0<p<q and define

    A = 4(12nd+2n+10t),       R = ⌈ A^((q−p)/p) ⌉.

The powers concern integers; take the smallest integer R with R^p≥A^(q−p). Since U=N+ℓ≤4N≤AR, we have U^(q−p)≤A^(q−p)R^(q−p)≤R^q. Thus the girth is at least 6R−2≥R≥U^(1−ε). For fixed p,q the construction is polynomial in n₀: d=O(n₀²), A=O(n₀³), U=O(A^(q/p)), and integer roots can be computed exactly. Graph generation just lists positions and their edges. Out-of-range binary thresholds r>n₀ map to a fixed no instance of both languages; at order zero, r=0 maps to a fixed yes instance. The common-class assertion is for admissible nonempty inputs.

The two target languages belong to NP and DP respectively. Sort the degrees to get a. Guess and check a set of size at most a+1 for the first language. For equality intersect that language with the complement of the corresponding NP test with bound a. Here DP means intersections of an NP language and a coNP language, not polynomial time. We use the [source theorems](SOURCES.md) that CLIQUE is NP-complete and EXACT CLIQUE, asking for the true maximum to equal r, is DP-complete. Completeness is for the indicated graph restrictions, not a claim that membership in the image of the reduction is efficiently recognizable. The restrictions are polynomially checkable by connectivity, bipartition and degree tests, and breadth-first search for girth with integer power comparison. Theorem 1 and the identity above give both hardness reductions.

## Corollary B. A long interval within one lift class

For s≥1, start Y with a path on 3s vertices. Attach three fresh vertices to each path vertex, each joined to that path vertex. In the first i groups, also join the first two fresh vertices, for 0≤i≤3s. An unchanged group contributes at most three to an independent set; a changed one contributes at most two. Both bounds hold even if the path vertex is selected, and both are attained by avoiding the path vertices. Thus Y has 12s vertices and α(Y)=9s−i.

The path edges split into two matchings by alternating edges. The three kinds of attachments and the optional pair edges give four more matchings, empty matchings allowed. Use adjacent twins once more. Each of the six matchings yields **two** perfect matching layers, taking straight or crossed matchings simultaneously for every edge present and pairing twins on unmatched vertices. Add one all-twins layer. The sheet count is n=24s and d=13 independently of i, and the layer union is exactly the twin graph. By Theorems 1 and 2,

    g−a = 8s−(9s−i) = i−s,      0≤i≤3s.

So the very same class contains **every gap from −s to 2s**. Fixed R gives U=Θ(s) and arbitrarily large fixed girth by choosing R large enough. Taking R as in Corollary A gives A=Θ(s), U=Θ(sR)=Θ(s^(q/p)) since U≥N≥12ndR. Thus the 3s+1 distinct values have cardinality Ω(U^ε). Any single real-valued estimate of g or g−a based solely on these state multisets must err by at least 3s/2 on some member. This is an information obstruction, not an inapproximability theorem against arbitrary algorithms.

## Scope

The finite transformation and exact state and girth assertions are checked in Lean. Both corollaries, the common covering interpretation, complexity classes, integer-root implementation and the auxiliary graph generator are not separate Lean claims. The results are motivated by the general [Yue et al. questions](SOURCES.md); they do not supply a structural characterization. Nor does combining anonymity and high girth subsume the different planar variant or the different radius-four construction.
