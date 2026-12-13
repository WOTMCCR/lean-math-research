# Independent Lean and semantic audit: CactusEquality

Audited exact commit 4e0400fafc9688740d1c1f19909f6cf11426d41e,
project work/2026-12-13/projects/CactusEquality. This is independent of
the preceding #298 build and the previous prose cactus review. No public
action, user-repo modification, original-source contact or priority claim.

## Build and trust checks

Exact Git source tree was freshly extracted with git archive and all
project imports compiled into a new empty output directory. No project
object file was reused. Used pinned Lean 4.35.0-rc2, commit
11acb17ec6b07a8f9e9173e6845197929540936b, and the pinned Mathlib source
head 065356127b1dc0016f66b7283ce0ce2c4055aa55. All package-lock source
heads were checked clean and identical. Reused a matching Mathlib
dependency cache and the same 22-entry missing-module overlay already
audited under #298. This is not a full from-source dependency build.
Built with the package's autoImplicit and relaxedAutoImplicit disabled
and with warnings fatal on every module except the deliberately unsolved
Challenge. Trust-token scan found no sorry/admit/custom axioms,
native_decide, unsafe/implemented_by or bypass option in solution
sources; exactly five sorry holes in Challenge. Axioms imports
Solution only. Cactus graph domain is byte-identical to the previously
source-verified upstream-compatible #298 domain. Semantic script
compared the five target statements and fourteen local definition
bodies across the separate Challenge and proof namespaces.

**Independent strict build and full transitive kernel replay PASS.**
All 37 modules rebuilt at 08:49:59 UTC. The output contains all five
exported statement types and 23 independently executed `#print axioms`
entries, each exactly `[propext, Classical.choice, Quot.sound]`.
`leanchecker -v --fresh Solution` exited 0; started 08:49:59 UTC and
finished 08:59:36 UTC (577s). `--fresh` replays project and imported
constants in a new Lean kernel environment, not a second kernel
implementation. Hashes are listed in SHA256SUMS.

## Exact Problem 5.1: ordinary connected cacti, including K₂

The [published journal PDF p.201](https://amc-journal.eu/index.php/amc/article/download/1378/1284)
asks to characterize connected cacti satisfying gamma_t=a+1, numbered
Problem 5.1 (draft Problem 10). A Ring is an ordinary simple cycle:
an injective finite cyclic listing of length at least three, with
adjacencies for every step, including the last back to the first.
Its indexing outside the finite range is immaterial; any ordinary
simple cycle gives such a listing. Ring.hasEdge is undirected adjacency
of consecutive entries in that listing. EdgeCactus explicitly demands
equal undirected edge membership when two cycles share an edge. This
is the standard edge-disjoint-cycles condition, not an equality test
on walks, orientations, start points, or the tail of the indexing
function. It does not inadvertently require all cycles to be induced.
Connectivity and order >=2 are separately supplied by the public
theorem. K2 is included, with both vertices marked and each vertex
adjacent to exactly one mark.

The right hand side CactusForm is a finite, graph-only structural
description. Its public dependency closure uses cyclic index
functions, Ring and its finite vertex sets, external attachment,
terminality, pruning, Joined (induced-subgraph connectivity in cut
form), and LeafCode. No total domination number, annihilation number,
optimality predicate, Strict, TightTree, SeparatedCycles, or internal
Reduction occurs in that closure. Internal Reduction/TightTree does
encode an intermediate sharpness bound, but is not the returned
definition. Instead:
  1. Base connected acyclic set with a LeafCode.
  2. Base full cycle of length not divisible by four.
  3. A terminal cycle of length 2 modulo 4, followed by the form on the
     result of keeping its root and one neighbour as a leaf.
The induced graph shrinks by length minus two, at least four, so the
third clause terminates. Under the cactus condition a full cycle has
no chord (a chord would form another cycle sharing edges). This is an
exact recursive structural classification answering the actual published
question; it does not reuse gamma or a to decide membership.

A LeafCode P is internal to the tree U: exactly one neighbour in P for
every vertex of U, every leaf marked, and each mark has degree at most
two. For clarity: P is itself a total dominating set; any other total
dominating set must hit every marked open neighbourhood, which are
disjoint by exactly-one incidence. Also double counting gives
2|P|=|U|+ell because all leaves are marked, marks have degree 1 or 2,
and the total marked incidence is |U|. Necessity uses a self-proved
forest covering/packing dual and saturation: choose a target with at
most one shared neighbour inside the induced forest on targets and
shared witnesses, remove targets hit by choosing that witness, and
induct; equality then forces exactly one incidence, all leaves marked,
and each marked degree at most two. Thus the code is not circular.
The usual whole-tree packing/total-domination equality is
[Rall, 2005, Lemma 10](https://bibliotekanauki.pl/articles/744287.pdf#page=4),
DOI 10.7151/dmgt.1257; this Lean development proves its target-subset
auxiliary so makes no assumption of Rall or DHH. In ordinary prose
the known DHH (2013) labelled Gamma tree family is equivalent for
n>=3, with K2 separate, but the compiled endpoint here is the local
certificate, not the named Gamma generation operations or an additional
one-shot description of all attachment supports.

## Exact Problem 5.2 and other endpoint scope

For a standard connected block graph every simple cycle is contained
in a biconnected block and that block is a clique, so every cycle's
distinct support vertices are pairwise adjacent. A connected non-tree
has a simple cycle, and on three vertices such a finite simple graph
is exactly K3; excluding it gives order >3. Thus the Lean assumptions
are supplied for every graph asked about in Problem 5.2 (draft 11).
The proof extracts a triangle from a cycle clique and uses the stronger
statement that any triangle in a connected graph of order >3 implies
gamma_t<=a, regardless of blocks. This excludes equality g=a+1 and
answers no. The numerical criterion endpoint separately covers all
connected order>=3 graphs; it is not the only characterization used
in the answer to 5.1.

The row model of the concrete identified hexagons is exactly the two
six-cycles sharing vertex 0, and the theorem states connectedness,
m=12, a=6, and gamma=6. This refutes the claimed example in the
author's earlier draft and in [Jakovac 2026 v2, section 4](https://arxiv.org/html/2609.10795v2#S4),
not the final 2019 article, which already connects disjoint C6's with
a three-edge path and has n=14,m=15,g=8,a=7. Do not advertise that
corrected example as new. The exact final two question numbers are
5.1 and 5.2 (verified from the published PDF) and remain the proper
attribution. A bounded literature screen did not locate their full
structural resolution; this does not establish priority.

## Independent bounded evaluation

The accompanying standard-library checker implements LeafCode as
exact cover by admissible open neighbourhoods with mandatory leaves,
and recursively evaluates the graph-only CactusForm, separately
computing gamma by exact hitting set and a by sorted degree prefix.
On 28,135 connected graph fixtures (all labelled on orders 2..6 plus
larger structured/random samples), all 6,734 cacti agreed, including
K2, 363 tree certificates and 233 cyclic certificates; 697
terminal-certificate attempts were exercised, including 160
Gamma-tree cases with two substituted cycles. A separate Tarjan
biconnected block decomposition agreed with a cycle-clique checker
on all graphs and verified the target inequality on 3,372 eligible
block fixtures. These diagnostics are bounded evidence, not a
substitute for either the proof or its Lean replay.

## Release boundaries

Proof verification here is local Lean, not public registration,
editorial review, external kernel validation, or official sandboxed
Palomar Comparator. At this core snapshot no formalization.yaml is
in the selected directory; packaging may occur later in a separate
snapshot. The selected directory has its own LICENSE. An eligible
public release snapshot, root licence, structured metadata and any
separate Comparator checks need their own receipts. This audit
performed no external submission or publication.

The later packaging commit 48976e4caf03169ecce3ae179d4cdfb7dda0e7cd
adds a formalization.yaml and report/evidence but has no differences in any
of these Lean sources, toolchain, Lake configuration/manifest, or
Comparator JSON. That byte-level identification is distinct from auditing
its packaging and external checks. Its committed normal source Comparator
receipt records exit 1 at a read-only `/root` sandbox setup, not an
accepted source Comparator run.

