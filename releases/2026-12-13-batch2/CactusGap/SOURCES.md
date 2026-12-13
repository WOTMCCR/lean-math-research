# Sources, scope and related work

Research snapshot: 13 December 2026. The following is a bounded search, not a claim of priority or acceptance.

## Primary question

[Jun Yue, Shizhen Zhang, Yiping Zhu, Sandi Klavžar and Yongtang Shi, Discrete Mathematics 343 (2020), 111707](https://www.sciencedirect.com/science/article/pii/S0012365X19303851), [DOI](https://doi.org/10.1016/j.disc.2019.111707). References below use the [author preprint](https://arxiv.org/abs/1904.12141).

* [Page 2, Conjecture 1.1](https://arxiv.org/pdf/1904.12141#page=2): connected graphs on at least two vertices. The set condition is imposed only on outside vertices.
* [Page 3, conventions and Section 2](https://arxiv.org/pdf/1904.12141#page=3): cycles in a cactus are pairwise edge-disjoint. The examples attach a single central vertex to $t\ge4$ disjoint cycles of lengths $3k_i+1$ and add pendant leaves. There are $t$ qualifying cycles; the gap is $\lceil t/3\rceil$. When $3\nmid t$ the new bound is already attained in that work. For $3\mid t$ it is one larger. Section 4 supplies a positive result for a subclass of bipartite cacti.
* [Page 13, final questions](https://arxiv.org/pdf/1904.12141#page=13): Problem 5.1 asks which cacti satisfy the additive-one inequality. Problem 5.3 asks which cacti attain equality and then asks for a broader characterization. The two finite, nonoptimizing structural tests here address exactly the cactus questions. They do not settle Problem 5.2 or the general-graph clause of 5.3.

## Distinguishing nearby results

* [Desormeaux, Henning, Rall and Yeo, Discrete Mathematics 319 (2014), 15–23](https://www.sciencedirect.com/science/article/pii/S0012365X13004792) give the tree result and an equality characterization. [Hua, Filomat 38(2) (2024), 637–643, Theorem 1.3](https://www.pmf.ni.ac.rs/filomat-content/2024/38-2/38-2-21-20290.pdf) proves the inequality for all unicyclic graphs.
* [Jakovac, Discrete Applied Mathematics, DOI 10.1016/j.dam.2019.01.020](https://doi.org/10.1016/j.dam.2019.01.020) studies block graphs. [Author PDF, Proposition 7](https://omr.fnm.um.si/wp-content/uploads/2019/01/2D-Annihilation-Block-5.pdf#page=15) treats cacti all of whose edges lie on even cycles. This is not the characterization for arbitrary cacti.
* [Bujtás and Jaskó, Bounds on the 2-domination number](https://arxiv.org/abs/1612.08301) is wider context on the invariant. [Courcelle and Mosbah, Monadic second-order evaluations on tree-decomposable graphs](https://doi.org/10.1016/0304-3975(93)90064-Z) give a general framework. Efficient evaluation on bounded-treewidth graphs is not the novelty at issue. The point here is the exact **local loss decomposition**, the unique exceptional cap and word, and its sharp purely geometric consequence. Classifying by these tests is not the same as a forbidden induced-subgraph characterization.
* The chain witness, its leaf calculations and the rank-only inequality belonged to the earlier TwoGap work in this research program. The cyclic word certificate, cap accounting, all-cactus proof, intrinsic bound and exact number of qualifying cycles are separate here. Earlier work on **total** domination in SharpAll and CactusEquality is not about this invariant.

## Limited prior-art screen

Searched for the two invariant names together with cactus, cacti, characterization, Problem 5.3, Yue, $3k+1$, and recent 2025–26 variants. The latest primary papers found in these searches did not provide either this classification or the qualifying-cycle count. The [Palomar keyword checks](verification/cactusgap-palomar.log) include the conjunctions, source arXiv identifier, and the first page of the broad 2-domination query. The one result for “annihilation number” dealt with residue and independence. Indexing, spelling, recency, pagination of broad queries and unpublished results all limit the screen. No conclusion of priority follows.

## Mathematical definitions

Apache-2.0 definitions are taken from [Formal Conjectures at 8d74a57](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph), SimpleGraph directory:

* [Domination.lean, lines 124–133](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean#L124-L133): the outside-set demand, decision instance and least-cardinality number.
* [Degrees.lean, lines 43–44](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean#L43-L44): the degree multiset.
* [AnnihilationNumber.lean, lines 31–38](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/AnnihilationNumber.lean#L31-L38): the multiset supremum.

These fragments were collected under pinned Mathlib imports. The theorem statements themselves are independent follow-up statements. No claim of inclusion in Formal Conjectures, Palomar, or any upstream database is made.

## Proposed external disposition

**Not submitted to a registry.** A possible future Palomar project would list the seven public theorems in comparator.json in their present order. Suggested scope: “A structural characterization for ordinary 2-domination versus annihilation in connected cacti, and a sharp geometric bound by qualifying cycles.” Credit the question proposers, existing examples, previous chain proof and automation as in formalization.yaml. Recheck the protected source workflow and the platform rules on the actual submission host before any registration. There is no upstream PR, registry record or external contact implied by these files.
