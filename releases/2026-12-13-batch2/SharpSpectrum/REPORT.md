# Degree sequences and edge spectra of the extremal graphs for total domination and annihilation

Private mathematical research report · 13 December 2026 UTC · CCR (WOTMCCR). Autonomous AI derivation and formalization; [role disclosure](formalization.yaml), [literature and source ledger](SOURCES.md), [verification](VERIFICATION.md).

## Abstract

For finite simple undirected connected graphs we characterize which degree multisets admit a realization with total domination one above the annihilation number. Beyond positivity, only the order, the degree sum and the multiplicities of one and three are needed. We derive the complete order–size–leaf spectrum, including the maximum size and three periodic exceptions. A bound on the count of twos yields a short solution to a related catalogue inequality.

## 1. Definitions

All graphs are finite, connected and simple, of order n ≥ 3 unless indicated otherwise. Every vertex of a graph, **including any selected vertex**, must have a neighbor in a total dominating set. Let g be the minimum size of such a set. Given the nondecreasing degree list, let a be the greatest prefix length whose sum is at most the number m of edges. A graph is **sharp** if g = a+1. Write r = m+1−n for the cycle rank, ℓ for the number of leaves, t for the number of threes, and n₂ for the number of degree-two vertices. In formulas below the plain letter l also means ℓ.

The [structural appendix](CLASSIFICATION.md), [cactus proof](CACTUS.md) and [covering proof](BOUND.md) give all prerequisites. Two facts are crucial. First, sharpness is equivalent to 2g > m+ℓ. Second, sharp graphs have a structural description which is independent of a and g. Neither fact is assumed as a new axiom. For any sharp graph, 2a ≤ m+ℓ, so the strict criterion pins down the values **a = floor((m+ℓ)/2)** and **g = a+1**. This also holds on the separate two-vertex graph.

## 2. Realization

Given a multiset D of length n≥3 and sum s, let l and t be the counts of ones and threes. We ask for the existence of **at least one** sharp realization. For example, the multiset with three ones, five twos and one three has both sharp and nonsharp realizations. Take a degree-three center with three pendant paths of lengths 2, 3, 3 for a sharp realization, or lengths 1, 1, 6 for a nonsharp one.

**Theorem 1** (SharpSpectrum.degree_sequence). All entries must be positive. Subject to this, D has a sharp realization iff at least one holds:

1. s = 2n, l = 0 and 4 does not divide n;
2. s = 2n+2, l = 0, n ≥ 10, n ≡ 2 (mod 4), t=2;
3. for integers r,d ≥ 0,
   s+2=2(n+r), b=l+r≥2, n=3l+7r+4d, and t≥r.

These alternatives need not be disjoint. Indeed row 2 can be restricted to n=10 because all larger instances there also satisfy row 3. The cyclical excess in any realized multiset is r=m+1−n, where m=s/2. K₂ is the separate trivial two-vertex exception. No graphicality assumption is needed in this result beyond positivity and the stated arithmetic conditions.

### Proof of necessity

For an edge-cactus use the sharpness certificate established in [the structural appendix](CLASSIFICATION.md). In a leaf-coded tree each marked vertex sees exactly one other mark, so the marks come in disjoint pairs. Every leaf and its support are marked and no two leaves share a support. A connected graph of order at least three has no adjacent leaves. Thus the number of marks is 2(l+p) for some p≥0. Double counting gives 2|P|=n+l, hence n=3l+4p. The tree degree sum also implies l≥2. The marks are unique: for two choices, let D be the disagreement. Every neighbor of a vertex in D has at least two neighbors in D, one of each difference sign. Each disagreement vertex has at least two neighbors since leaves are forced and there are no isolated vertices. If D were nonempty the forest induced by D and all its neighbors would have minimum degree at least two.

A bare cycle is row 1. In the remaining cactus case contract a terminal cycle of length 4k+2 to a pendant edge, k≥1. Degrees off the cycle do not change, the number of leaves increases by one, and r drops by one. Every leaf in a sharp tree of order at least three has a degree-two support with no other leaf neighbor. These two properties survive reversing a contraction: the new leaf's support was degree two before re-expansion, hence it becomes a degree-three cycle root. It had no other leaf neighbor, so every old leaf retains its degree-two support. The pruned graph has order at least three and at least one leaf, so cannot be a bare cycle or K₂. Each reversal adds 4k vertices and one distinct three; this proves row 3. For the noncactus alternative the existing classification gives exactly three internally disjoint arms of length 1 mod 4, at most one of which has length one. The endpoints are degree three, all others degree two, giving row 2.

In any connected nontrivial graph, 3n ≤ 2m+2l+n₂ by the handshake identity. In row 3 this implies n₂≥l+5r+4d+2. Together with the other two rows, for n≥4 sharpness forces both n₂≥4 and n₂≥l+3r+2. For n≥11 sharpness forces 3l+7r≤n. No graphs on 4 or 8 vertices can be sharp. This also proves the requested inequality in UHD #299, including the exceptional triangle where n₂=3. See MarkedStats, CactusStats, DegreeShape and DegreeConsequences for the local formal proof.

### Proof of sufficiency

In row 1 use a simple cycle. In row 2 use the three paths of lengths 1,5,n−5. In row 3 the same handshake computation guarantees enough twos to split off l ones, r threes and l+5r+4d twos. The remaining b=l+r entries are all at least two and sum to 3b−2. Subtract one from each and realize the resulting positive sequence of sum 2b−2 by a tree on b hosts. Attach a path with two new vertices to each host. This tree has b disjoint triples, each requiring two choices in every total dominating set: the support is forced and one of its neighbors is required. All leaves have degree-two private supports.

Operation on a leaf x with support y: append four fresh vertices x–a–b–c–d, optionally closing d–y. Apply the open operation the prescribed number d of times; apply the closed operation at r distinct leaves, consuming each selected leaf and producing one new three at its support. The closed operation creates one 6-cycle. The freshly extended support in the open case is c; neither operation disturbs other leaves' private supports. The resulting degree multiset is exactly prescribed.

Each operation increases the total domination number by at least two. Indeed, project any total dominating set to the old graph. The new targets b,c require two selections, one each from {a,c} and {b,d}. If y is absent, x forces a and d forces c, so there is a spare selection to insert y. In the closed case, if x is absent and d is selected, then a forces b, giving another spare to insert x and restore coverage of y. Other old targets have no new neighbors. The two charges use disjoint pairs and can be made simultaneously. The final g is therefore at least 2b+2r+2d=(m+l+1)/2, proving sharpness by the strict criterion.

The base tree is the known two-corona construction. The open extension has prior labelled-tree antecedents; see [SOURCES.md](SOURCES.md). The reconstruction does not claim graph uniqueness. For instance, when both row 2 and row 3 hold, one obtains nonisomorphic sharp realizations, one with and one without a theta. All realizations and independent tests remain private.


## 3. Numerical spectra

**Theorem 2** (SharpSpectrum.parameters). A triple (n,m,l) occurs exactly when either (i) m=n, l=0 and n is not divisible by four; (ii) m=n+1, l=0, n≥10 and n is 2 mod 4; or (iii) r,d≥0 satisfy m+1=n+r, l+r≥2 and n=3l+7r+4d.

Necessity follows immediately from Theorem 1. For sufficiency take the cycle or three-arm graph in the first two cases; in case (iii) use any tree on b=l+r hosts, for example a path, and apply the same extensions. This dispenses with any condition on t because the construction supplies the needed threes.

**Theorem 3** (SharpSpectrum.sizes).

For n≥3, the possible ranks r=m+1−n are exactly:

- r=0 for n≥6 except 7, 8 and 11;
- r=1 except when n is 4, 8 or 12;
- r=2 for n=10 as a separate theta exception;
- r≥2 when n≥7r and n−7r is not 1, 2 or 5.

Indeed, with r≥2 case (iii) admits exactly the nonnegative values n−7r expressible as 3l+4d. The missing nonnegative integers are 1, 2 and 5, since 6, 7 and 8 occur and adding 3 preserves feasibility. For r=2 the extra theta values 14, 18, ... already occur there; 10 is exceptional. For r=0 take l≥2, so subtract six first. For r=1 the bare cycles suffice unless four divides n. In the latter case l≥1 and 3l+7 must be divisible by four, so l≥3, and the construction works for exactly the multiples of four from 16 on.

**Theorem 4** (SharpSpectrum.maximum). For n≥11 the maximum rank is floor(n/7) minus 1 if the remainder is 1, 2 or 5, with no deduction otherwise. Maximum size is n−1 plus this rank. The quantifiers in the maxima specify both an attaining graph and a bound on every allowed graph. For n≥3 the only orders admitting no sharp graph are 4 and 8.

For the upper bound use Theorem 3. If the remainder is not forbidden and the quotient is at least two, use that quotient directly. If the remainder is forbidden and the reduced quotient is at least two, the new remainder is between 8 and 12 so is feasible. For n≥11 the small cases with proposed rank zero or one follow directly from the first two rows of Theorem 3. In particular at n=11 a bare cycle works; at n=12 the maximum is attained by a tree.

## 4. Catalogue corollary

**Corollary 5** (SharpSpectrum.wowii299). In every connected simple graph of order greater than two, g ≤ a + n₂. Indeed the general bound g ≤ a+1 suffices if n₂ is positive, and the necessity argument above excludes sharpness when n₂=0. The triangle is covered. For a shorter direct proof, a putative sharp graph with no twos would have an attained annihilation cutoff of at least three, which contradicts the high-cutoff inequality from [the covering appendix](BOUND.md). This is [Written on the Wall II, 299](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=175), a corollary rather than a separate main claim.

## 5. Scope

The four spectrum results and the catalogue inequality are the five public theorem statements in [Solution.lean](Solution.lean). The [finite checks](CHECKS.md) exercise the distinction between existence and universality but are not premises of the proof. No public submission, proof of priority or human review is claimed.
