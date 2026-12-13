# Independent audit: SharpSpectrum

Exact commit: 67e1bf690f9709bbcd928f5be4d0e8b76f55da8d.
Target: work/2026-12-13/projects/SharpSpectrum and corresponding
private notes/degree-spectrum.md (the archived note is hashed).
No project checkout edits, external submission, publication, email
or registry marking.

## Statement/source fidelity

* `SharpSpectrum.degree_sequence` concerns existence of at least one
  simple connected sharp realization on all n vertices. The multiset
  equality retains repeated degree values; neither the number of
  distinct degrees nor a sorted-list order is used. Any finite graph
  is equivalent to one on Fin n by relabeling. The conclusion is not
  that every realization of the admitted multiset is sharp: exhaustive
  testing found the graph6 countercontrol H?ABAag with admissible
  degrees (1,1,1,2,2,2,2,2,3), gamma_t=4 and a=5.
* The three cases use n=D.card, s=D.sum, l=D.count 1 and t=D.count 3,
  with positivity explicitly required. In the residual branch
  n=3l+7r+4d, s=2(n+r)-2, b=l+r>=2 and t>=r. Handshaking gives at least
  l+5r+4d+2 copies of degree two: each other degree is at least three.
  After deleting l copies of one, r copies of three and l+5r+4d
  copies of two, the residual bag has b entries at least two and
  sum 3b-2. Subtracting 1 from each gives a positive tree bag of sum
  2b-2. Thus graphicality need not be assumed; positivity and conditions
  force a realizable pattern. This is a typical place to mistake
  set cardinality for multiplicity or to omit the restriction t>=r.
* `parameters` drops the degree-three information only after existence
  is established, and l is exactly the number of degree-one vertices.
  The arithmetic witness on hosts can choose a path, furnishing the
  unrestricted required number of degree-three positions.
* `sizes`: the projection is to r=m+1-n, the cycle rank of a connected
  graph. No negative/truncated ranks can enter: the endpoint states
  m+1=n+r with r natural. For r=0, n-6 must be 3l'+4d; for r>=2,
  n-7r must be 3l+4d except the 10-vertex theta. The coin semigroup
  misses exactly 1,2,5; r=1 incorporates bare-cycle cases and the
  fringed construction at n multiple of 4 for n>=16. Excluded
  orders n=4,8 and r=1 exception n=12 were retained.
* `maximum`: for each n>=11 both attainment and every-graph upper
  bound are formalized, not just a coarse bound. Write n=7q+s.
  If s is 0,3,4,6 then q is admitted (for q=1 check r=1).
  If s is 1,2,5 then q is excluded and q-1 is admitted, since for
  r>=2 its residual is s+7=8,9,12. Low q boundaries
  include n=12 (q-1=0), n=15,16,19 (q-1=1). The maximum m is
  n-1+this rank. At n=10 the theta (`1,5,5`) has m=11
  and invalidates naively using that formula down to ten vertices.
* `wowii299` exactly matches [UHD Written on the Wall II, p.175](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=175):
  simple connected graph of order strictly greater than two,
  gamma_t <= a + count(all vertices of degree exactly two).
  The source archive's indexed lines 7808-7821 identify number
  299, 1 March 2007, open in that snapshot, with only date in
  comments and the usual definitions. K2 would fail #299
  because gamma_t=2, a=1, and no degree-two vertex, so the original
  strict order restriction matters. Open is the snapshot label,
  not evidence of historical priority. The separate executable
  Alternate299.lean proves the same exact inequality from the
  earlier cutoff alone: if a degree-two vertex exists use +1;
  otherwise choose gamma_t smallest degrees. A degree >=3 allows
  the high-cutoff bound and otherwise they are all leaves, with
  total sum at most m. Its standard-axioms-only compilation passed.
  This is a corollary, not a separate flagship discovery.

Challenge and Solution's five endpoint headers match after whitespace
normalization. The four numeric definition bodies match independently.
The five graph-domain definitions are unchanged; total domination
uses open neighborhoods even for set members; annihilation uses
submultiset with sum <=m, equivalent to sorted-prefix form. Scope
operators so far inspected at source level; comparator config names
the five endpoints, not hidden definition holes.

## Provenance and claims boundary

[Desormeaux–Haynes–Henning, 2013](https://www.sciencedirect.com/science/article/pii/S0166218X12003551)
already characterize sharp trees. [Desormeaux's primary dissertation](https://hdl.handle.net/10210/6158),
Chapter 9 §9.5, printed pp.147–148 (searchable PDF lines 4335–4353),
gives the same base blossom: attach a disjoint length-two path to
each vertex of a nontrivial host tree, with the exact values in the
current note. §9.7.1, printed p.154 (lines 4503–4553), attributes
the +4-at-leaf and +3-and-one-new-leaf operations to Chen–Sohn
(2011). Do not claim the base blossom, tree-only congruence, or
open tree graft as novel. Bounded searches for degree multiset/
sequence realizability, extremal sizes, residue seven, or the
verbatim #299 source found the previous classwise bounds, the
already-known tree statements, and multiple unrelated claims
about 2-domination (not total domination). The 2026 minimum
degree two result [Jakovac v2](https://arxiv.org/html/2609.10795v2)
has a necessary degree-cutoff condition and examples, not the
exact degree sequence or size spectrum. The earlier cactus,
composite, generalized-theta and quasi-tree provenance limits
are unchanged; absence from these searches is not a priority claim.

## Build and adversarial evidence

Exact Git clean archive, new project objects, Linux Lean 4.35.0-rc2
(11acb17ec6b07a8f9e9173e6845197929540936b) and pinned Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55 with independent HEAD
and clean checks for all nine manifest dependencies. Cached
dependency objects include the previously audited 22-module Mathlib
overlay; no previous project object is borrowed. Forty-six source
modules are byte-identical to the earlier SharpAll audit. The
five intentional holes in isolated Challenge.lean are not imported
by any proof. The proof sources have no forbidden trust bypass.

Independent strict build passed all 67 source modules at 10:14:37 UTC.
The separate parser found exactly 52 distinct expected actual axiom
records, all exactly [propext, Classical.choice, Quot.sound],
including all five endpoints. It verified the five intentional
Challenge warnings are the only warnings. A fresh complete transitive
Lean kernel replay of Solution then finished at 10:22:37 UTC (480 s)
with exit 0. See rebuild.log, axiom-records.log, and SHA256SUMS.

Independent finite checks verified the exact degree spectrum in
both directions across 273,191 connected graphs of orders 3..9
and 11,716,571 of order 10; in addition the direct #299 inequality
held on all 11,989,762 graphs. Tested all 125,462 candidate multisets
with entries 0..n+1 for n<=9, as well as every size and every leaf
count in that complete small census. All arithmetic rank projections
and maxima for n=3..600 matched (25,842 feasible rank pairs).
Two separate solvers agree with the theorem: the C++ solver searches
all minimum-size subsets on n=10, the Python solver computes exact
minimum hitting sets of open neighborhoods. Exactly four order
10 graphs are sharp, with edge counts 9,10,10,11 and the expected
degree bags; the unique size-11 graph is I?BDA_ge? (the theta).
Independent Prüfer-path/star/random host constructions gave 210
exact optimal edge witnesses covering every order 11..71, including
both extreme feasible leaf counts for each maximum and all modulus
boundaries; the open-neighborhood minimum was recomputed exactly.
The n=10,14,18,22,26 theta constructions also passed.

Sources for the raw fixtures: [NetworkX Atlas](https://raw.githubusercontent.com/networkx/networkx/main/networkx/generators/atlas.dat.gz)
for orders 3..7 (snapshot hashed), and [McKay's graph archive](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)
for orders 8..10 (snapshot hashes recorded).

The finite corroboration is not a proof, nor was the official
sandboxed Palomar Comparator or any registration executed here.

## Packaging scope

Documentation commit 20cd40a7927993bb45e3a9e67ae6ac0666ca4e3c
adds no changes to Lean proofs, comparator, or dependency pins
relative to audited core 67e1bf690f9709bbcd928f5be4d0e8b76f55da8d.
That package's static Lake.Check comparison of exported semantics
and axiom dependencies reports exit 0 for the same five endpoints.
It separately records the ordinary end-to-end source Comparator
as exit 1 because the cloud executor's bwrap cannot create /root
(read-only filesystem). Neither those static checks nor this
independent fresh kernel run imply an official sandboxed pass.
No Palomar registration or other public action occurred.

Sources, private reports, execution logs, and repeatable checks
are identified by SHA256SUMS.

