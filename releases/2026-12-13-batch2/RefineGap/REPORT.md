# How much of the 2-domination gap is invisible to color refinement?

**Abstract.** Let g and a denote ordinary 2-domination and annihilation. On connected bipartite 2-degenerate graphs of radius at most four, membership in g≤a+1 is NP-complete and membership in g=a+1 is DP-complete. More strongly, the outputs of these reductions for **all source graphs and admissible thresholds of a given order** can be made indistinguishable by color refinement. A separate explicit family realizes every integer between 1−s and 1+s as g−a within one class of order 375s+24. This concerns [Yue et al., Problem 5.2 and the general question following Problem 5.3](SOURCES.md), not a structural classification of those classes.

A set D is 2-dominating when every vertex **outside** D has at least two neighbors in D; g is its minimum cardinality. The annihilation number a is the maximum number of entries in the degree multiset whose sum is at most the number of edges. Equivalently take the largest affordable prefix of the nondecreasing degree list.

An anonymous state procedure starts every vertex with a common state. In round i+1, a vertex updates from i, its previous state and the entire **multiset** of its neighbors' previous states, using one common function. We compare the entire multiset of vertex states after every round. The alphabet (in Lean, X : Type) and update rule are unrestricted; an arbitrarily deep injective color refinement is a special case. A common class below means equality for **every** such procedure and **every** round. It does not mean that a more powerful algorithm is unable to distinguish the graphs.

## Theorem 1. Balanced coding and exact transfer

### The incidence gadget

Let P be any indexed set system of m subsets of n points, each subset of size at least two. Repetitions are allowed. Write s for the number of incidences and τ for the minimum size of a hitting set. Let k≥0. Put N=n+3k, t=n+s+3.

Make a vertex z and N vertices x, one for each point and 3k more dummies. Join each x to z. Give z and every x two private leaves. For each set make one y adjacent to its members' x vertices and give y one leaf. Finally take t disjoint squares; join one corner of each to z by one edge and give each of its other three corners a private leaf. Write L=2N+2+m+3t for the number of leaves.

This graph H is connected and bipartite: the x form one side with the square ports and their antipodes, the y, z and other corners the other side, and leaves use the opposite color from their parent. All vertices are within four edges of z. When every set has size two the graph is 2-degenerate: peel leaves, then now-degree-two y, then x, the non-port square corners, ports and z. The degree is not bounded.

Every leaf must be selected: it can never have two selected neighbors. Each square requires two selected corners: omitting any three leaves a corner with both square neighbors omitted and only one possible outside neighbor. Selecting the two neighbors of the port is sufficient. Choosing a minimum hitting set among the x then dominates everything else as required: the private leaf serves each y once, a chosen point serves it again, and the hub and all x have two leaves. Conversely each unselected y has at least one selected point in its set. From the selected x vertices retain the real points, and for each selected y add a point in its set, giving a hitting set. Hence g=L+2t+τ.

The edge count M is L+N+s+5t = L+3(2t+k−1). Indeed each square adds four internal and one attaching edge besides its leaf edges. Every nonleaf has degree at least three; among the square corners and dummy x, at least 4t+3k nonleaves have degree exactly three. Thus a=L+2t+k−1. In particular **g+k=a+1+τ**, without truncated subtraction. The order L+N+m+4t+1 and size M are linear in n+m+s+k. This is an incidence-list construction; no optimization is used to build H.

Here we re-prove this earlier incidence gadget as a dependency. Keeping the row sizes constant is not enough to hide the input: a row vertex might see two point degrees which reveal the kind of row. We need **all** real points to have the same frequency.

### The balanced switch

For a graph G on n≥2 vertices let ω be its clique number. Take the n original vertices as points, and an additional private triple A,B,C for each **ordered** pair (i,j), including the diagonal. Add these indexed pairs as rows for this ordered pair:

| Source event | Rows, counting repeated rows |
|---|---|
| i and j are distinct and not adjacent | {i,j} and n copies each of AB, AC, BC |
| Otherwise | {i,A}, {j,A}, n−1 copies each of AB and AC, and n+1 copies of BC |

Rows in different positions are different constraints even if their members agree. A diagonal contributes two rows incident to the same original point, not a singleton. There are P=n+3n² real points and m=n²(3n+1) rows, all of size two. Each original point has 2n occurrences, once for each position among the ordered pairs. Every private point has 2n as well: in the second case A has two external occurrences, and B and C each have n−1 plus n+1 internal occurrences. Nonzero n−1 ensures a genuine triangle.

A hitting set has complement containing no pair row. Such a complement can retain at most one point per triple, and its retained originals must be a clique. Conversely take a maximum clique and **B from every private triple**; no row is contained in this set. Thus

    τ = P − (ω+n²) = n+2n²−ω.

For 0≤r≤n, choose k=n+2n²−r. Substituting gives

    g + ω = a + 1 + r,
    g ≤ a+1 iff ω ≥ r,        g = a+1 iff ω = r.

The input labeling is arbitrary: **RefineGap.coding** constructs a pair representation, **balance** proves the counts and formula, **shape** proves the graph restrictions, and **recognition** proves all three conclusions. These use a graph on fresh labels at each construction step; the graph is simple: repeated rows have distinct row vertices.

## Theorem 2. Identical state multisets

For any family of indexed pairs on P points in which each real point has frequency d, the graph above has a common equitable partition determined by (P,m,d,k). Write T=P+2m+3 for the number of squares in this notation. Here are the cells, their sizes and the cells seen from one member, using multiplicities:

| Cell | Size | Neighbor cells |
|---|---:|---|
| z | 1 | 2 hub leaves, P real points, 3k dummies, T ports |
| Hub leaves | 2 | z |
| Real points | P | z, 2 real leaves, d rows |
| Dummies | 3k | z, 2 dummy leaves |
| Real leaves | 2P | real point |
| Dummy leaves | 6k | dummy |
| Rows | m | row leaf, 2 real points |
| Row leaves | m | row |
| Ports | T | z, 2 side corners |
| Side corners | 2T | port, opposite corner, side leaf |
| Opposite corners | T | 2 side corners, opposite leaf |
| Side leaves | 2T | side corner |
| Opposite leaves | T | opposite corner |

Discard empty cells. Crucially, original points and private triple points are in **one** real-point cell; dummies are separate. By induction on the round, each cell has one state, identical in any two realizations of this table. The next update sees the same state and the same local multiset. The global cell sizes then give equality of all state multisets. Applying this to the switch proves **RefineGap.indistinguishable** for fixed n and arbitrary common k.

## Theorem 3. A consecutive interval

Choose t,k≥0. For each i between 0 and t, take t disjoint blocks of six real points. On the first i blocks take two disjoint triangles per block; on every other block use three disjoint pairs each repeated twice. Either way each block has six indexed rows and each point has frequency two. Hitting two triangles costs four whereas hitting three doubled pairs costs three. Therefore P=m=6t and τ=3t+i. The common table applies for every i. Direct substitution yields

    order = 156t+9k+24,       size = 180t+9k+26,
    a = 108t+7k+16,           g = 111t+6k+17+i.

This is **RefineGap.interval**, including the family, graph restrictions, exact values and all-round state equality. In particular take t=2s and k=7s. At order 375s+24 and size 423s+26, a is 265s+16 and g ranges from 264s+17 through 266s+17. Thus g−a takes **every** value 1−s,…,1+s. Already at s=1 there are three indistinguishable graphs with 399 vertices, 449 edges and a=281, but g is respectively 281, 282 and 283.

No single numerical prediction from these state histograms can have worst-case additive error less than s for g or g−a. This follows just by taking the two endpoints. Even randomizing the final prediction, but not providing any distinguishing input, gives worst-case **expected** absolute error at least s by the triangle inequality. This is an explicit estimator obstruction, not an NP-hardness-of-approximation assertion.

## Consequences and exact scope

For fixed source order n≥1 and any 0≤r≤n, first add n−r universal vertices forming a clique, then r isolated vertices. The padded graph has 2n vertices and clique number ω+n−r; the isolates cannot improve a maximum of size at least one. Use threshold n on this padded graph. The output order and the common table depend only on n, and both decisions are preserved simultaneously. The encoding uses O(n³) vertices and edges in a graph model with input vertices explicitly listed. If binary r exceeds n both answers are no and a fixed no instance suffices. The empty input is trivial: at threshold zero both answers are yes.

The two target languages belong to NP and DP respectively. Sort the degrees to get a. Guess and check a set of size at most a+1 for the first language. For equality intersect that language with the complement of the corresponding NP test with bound a. Here DP means intersections of an NP language and a coNP language, not polynomial time. We use the [source theorems](SOURCES.md) that CLIQUE is NP-complete and EXACT CLIQUE, asking for the true maximum to equal r, is DP-complete. Completeness is for the indicated graph restrictions, not a claim that membership in the image of the reduction is efficiently recognizable. Checking the graph restrictions takes polynomial time by search, bipartite testing and repeated low-degree peeling.

The construction also yields equal homomorphism counts **from every finite tree**. Root the tree. For each possible image cell of the root, multiply over the child subtrees their sums of possible continuation counts against the neighbor multiplicities of that cell. Induction makes this independent of the specific root image, and a final sum against cell sizes gives the total. The two graphs are fractionally isomorphic as well: use the matrix with entries 1/|C| between corresponding cells C and 0 elsewhere, omitting empty cells. It is doubly stochastic and intertwines the two adjacency matrices because the total edge counts between cells are balanced. These are classical consequences of color refinement, not new equivalence theorems; see [the sources](SOURCES.md).

These conclusions apply to an anonymous message-passing network with permutation-invariant readout and identical initial features, or features determined by common cell information. In particular degrees can be obtained in one round. They do **not** give a lower bound against arbitrary algorithms, unique identifiers, random per-vertex features, nonlocal positional encodings, higher-order tuple updates or a readout with access to the adjacency matrix. The Lean predicate uses exactly a uniform initial state; the compatible-feature version follows by the same cell induction.

The finite statements of Theorems 1–3 are the Lean results. Source padding, machine complexity, estimator consequences, the general interpretation of anonymous updates and the supplementary scripts are not machine-checked as such. [Verification and scope](VERIFICATION.md) distinguishes kernel evidence from unexecuted protected preflight.
