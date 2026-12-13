# Independent Lean and semantic audit: SharpAll

Exact audited commit 0cb3cd6cfe9046870ade3739f89ffe1d4af69702,
work/2026-12-13/projects/SharpAll. Distinct from prior cactus
and WOW II #298 runs. No public operations or research-checkout edits.

## Rebuild and trust

The exact Git project was exported via git archive into a fresh
directory; no project object was reused. Lean 4.35.0-rc2
(11acb17ec6b07a8f9e9173e6845197929540936b), Mathlib source
065356127b1dc0016f66b7283ce0ce2c4055aa55. All nine manifest source
heads match clean checkouts. Existing pinned dependency objects
(including the previously audited overlay of 22 additional Mathlib
modules) were reused; this is not a full dependency source build.
Used autoImplicit=false, relaxedAutoImplicit=false, and warnings
fatal on every proof module. Challenge imports only Mathlib, has
five intentional statement holes, and is not imported by Axioms
or the proof. No trust-bypass identifiers in proof sources.

The Challenge and Solution have all five exact statement headers
(including the omitted DecidableEq binder on the subgraph theorem).
All 18 public structural definition bodies align; the standard
domination and annihilation domain block and cactus statement
definitions are byte-identical to the independently verified
versions in earlier audits. No optimization identifier or internal
Strict/TightTree/Reduction/SharpNow occurs in the predicates on
the public right-hand side.

Independent strict build completed all 50 modules at 09:24:08 UTC.
The independent parser counted 33 distinct declarations, each with
exactly the three standard axioms including all five compared endpoints.
Full transitive fresh Lean kernel replay started at 09:24:08 UTC
and finished at 09:32:25 UTC (497 seconds) with exit 0. It replayed
Solution from a fresh environment including its transitive imported
declarations. See rebuild.log and SHA256SUMS.

## Mathematical scope and theta semantics

For every connected finite nontrivial simple graph, g=a+1 iff it is
an edge-cactus with the previously audited graph-only local form,
or the whole graph is the exact union of three internally
vertex-disjoint paths from one endpoint to the other, each of edge
length 1 modulo 4. The optimization meanings are unchanged: g is
the minimum subset meeting every open neighbourhood, including
selected vertices'; the annihilation number is the maximum size
of a degree-prefix with sum at most the edge count. Optimizing
eligible degree submultisets is equivalent because the k smallest
degree values minimize the sum at fixed cardinality. K2 is included.

EdgeCactus compares symmetric edge membership of ordinary simple
cycles. It is not poised on equality of walk terms or different
starts/orientations; it does not assume cycles are induced. If two
cycles share an edge but differ, orient one to start at that edge.
An out-and-return segment with distinct ends gives a third path
external to one cycle alongside its two arcs; if all the
vertices are common, a differing edge is a chord giving a
one-edge third path. The reverse implication uses two union
cycles sharing one arm and differing in a nontrivial different
arm. Both directions are valid in simple graphs and the bridge
requires no connectivity hypothesis.

Theta has distinct endpoints, simple positive-length arms,
disjoint interior vertices, and pairwise sum of arm lengths >=3,
which exactly excludes two copies of an endpoint edge. The arms'
edges are therefore pairwise disjoint. PureOneTheta imposes all
graph vertices in the theta and graph edge cardinality equal
to the sum of arm lengths, excluding *every* extra edge or
additional vertex. That is stricter than merely finding a
spanning theta subgraph.

The congruence and maximality are substantive: sharp graphs
cannot contain a 4k-cycle or a proper odd cycle. Pairs of theta
arms that omit a path with an internal vertex give proper cycles
of length 2 mod 4. There is at most one other pair, and the two
sums involving the sole direct arm force that final pair sum
to be 2 mod 4 too. Thus all three arm lengths have equal odd
residue. The periodic defect argument rules out any additional
vertex or edge, yields strict inequality for residue 3, and
proves a lower bound for residue 1. With L_i=4k_i+1 and
K=sum k_i, n=4K+2, m=4K+3, a=2K+1, g=2K+2. The three numeric
equalities of the formal endpoint are m=n+1, 2g=m+1 and 2a+1=m.
The minimum permitted triple (1,5,5) has n=10,m=11,g=6,a=5.
No numerical claim about all generalized theta graphs is made.

## Hua et al. fidelity and precedence

Both [arXiv v1](https://arxiv.org/html/2111.03298v1) and
[arXiv v2](https://arxiv.org/html/2111.03298v2) §1, Thm 1.2,
as well as the indexed [publisher's final Introduction, DOI 10.1016/j.disc.2022.112965](https://www.sciencedirect.com/science/article/abs/pii/S0012365X22001716)
both prove the prior upper bound on nontrivial quasi-trees and
pose the subsequent equality characterization. Under connectedness,
their nontrivial quasi-tree is exactly a graph with a cycle and
a vertex z whose induced deletion is connected and acyclic.
Every original ring not containing z stays after deletion, and
every ring in the deletion is such an original ring. Thus in
Lean it is correctly encoded as Nonempty (Ring G), Joined on
univ.erase z, and z belongs to all rings. Removing z means deleting
the vertex and all incident edges, not deleting one edge or merely
disconnecting the cycles. K3 is included as a nontrivial
quasi-tree; trees excluded here are covered in the general theorem.

The answer under that hypothesis is genuinely nonrecursive:
a bare cycle with length not divisible by 4; a single terminal
cycle of length 2 mod 4 whose one prune gives a leaf-coded tree;
or a pure residue-one theta. In the terminal case, the quasi-
vertex cannot be the attachment root: deleting the root
disconnects the remaining cycle vertices from the external part.
The quasi-vertex is on the cycle and after pruning it is either
removed or a retained degree-one leaf, so nothing cyclic can
survive. OneRingForm uses no recursive CactusForm call.

The publisher's final Introduction and the author version both
credit Yue–Zhu–Wei, 2020, for generalized-theta bounds:
[DOI 10.1016/j.amc.2020.125240](https://doi.org/10.1016/j.amc.2020.125240).
The prior full publisher text (PII S0096300320302095) was not
accessible when checked; consequently this audit does not
assert priority for isolated theta congruences or exact counts.
The new verified scope is the full equivalence and in particular
the actual equality-classification question of Hua et al.,
not the already-known generalized-theta upper bound. Earlier
tree (DHH/Rall) and cactus/block (Bujtás–Jakovac) results
remain attributed. Lack of a matching bounded find is not a
first-ever claim.

## Independent adversarial finite checks

The standalone program computes g via exact open-neighbourhood
minimum hitting set, a via degree-prefix greedily, cacti by
Tarjan biconnected blocks, theta bridge by independently
enumerating all internal path sets, and pure theta by degree-
three endpoints and tracing arms while testing full coverage.
It evaluates CactusForm via graph-only rules and recognizes
nontrivial quasi-trees via literal vertex deletion, checking
the nonrecursive right hand side independently.

PASS on 302,263 connected fixtures, including 272,197 connected
McKay 8/9 graph6 inputs, 27,744 separate bridge tests, 16,699
quasi-tree cases, 1,665 added edges and 172 attachments to
explicit theta fixtures. Θ(1,5,5) gives (10,11,6,5);
Θ(5,13,17) gives (34,35,18,17); residue-3 controls are not
sharp. These finite checks are corroboration, not proof.

Local Lean build and kernel replay are distinct from official
sandboxed Palomar Comparator, public registration, editorial
status, and absolute priority. No public action was taken.


## Packaging scope

The subsequently documented package commit
8c3b247a705f315fef03694e725a840a32a31d57 adds no changes to Lean
source, comparator config or lock files from the audited core.
Its static official Lake.Check comparison log reports exit 0 for
the exported semantics/trust checks. Its normal source Comparator
run is separately recorded as exit 1 because this cloud executor's
bwrap could not create file /root (read-only file system). Neither
the static core nor these fresh kernel checks say the end-to-end
sandboxed comparator passed. At that intermediate commit the README
and the report link to a VERIFICATION.md that had not been added yet.

Report, raw build log, source hashes, source/provenance lookup,
and separate finite tests are hashed in SHA256SUMS.
