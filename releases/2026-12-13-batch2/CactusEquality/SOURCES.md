# Source and prior-work ledger · 13 December 2026 UTC

## Problem statements

* [Publisher PDF](https://amc-journal.eu/index.php/amc/article/download/1378/1284), DOI [10.26493/1855-3974.1378.11d](https://doi.org/10.26493/1855-3974.1378.11d). Independently acquired bytes: 365,849; SHA-256 c756a81d79f62f16fb9698ae8eb490ee9c8f20cd115f4440ba1f7eef9298641b. The introductory conventions specify finite simple undirected graphs of order at least two. The concluding section on printed p. 201 (PDF page 19) labels the two open questions **5.1 and 5.2**. The published link between hexagons is a three-edge path. [Independent receipt](verification/published-source.log).
* [Author manuscript, p. 19](https://omr.fnm.um.si/wp-content/uploads/2018/03/TD-Annihilation-Cactus-Block-6.pdf#page=19): the questions are numbered 10 and 11 there. Its example and [Jakovac, 2026, version 2, §4](https://arxiv.org/html/2609.10795v2#S4) discuss identifying vertices. The finite correction in this project is limited to this particular construction. It does not concern the 2019 journal example or negate the published inequality.

## Antecedents and contribution boundaries

* [DHH, 2013](https://doi.org/10.1016/j.dam.2012.09.006), Theorem 2 and §6, Corollary 12: equality on trees and a labelled construction. [Rall, 2005, Lemma 10](https://bibliotekanauki.pl/articles/744287.pdf) proves total domination equals open packing for trees of order at least two (PDF SHA-256 141975e37d1d3abe61d1b51ba2462fea7ddf0854eea3fde403ab68ce868e11a9). Our exact tree label is a saturation reformulation, proved directly in Lean; it is not the historical contribution claimed for this project.
* [Yue, Zhu and Wei, 2020](https://doi.org/10.1016/j.amc.2020.125240) concerns upper bounds for tree-like graphs. [Hua, Hua, Klavžar and Xu, 2022](https://arxiv.org/abs/2111.03298) covers quasi-trees and some composite graphs. [Hua, Xu and Hua, 2023](https://doi.org/10.1016/j.dam.2023.01.018) studies further classes. [Jakovac, v2](https://arxiv.org/abs/2609.10795v2) gives the minimum-degree-two upper bound. An upper bound by itself does not classify equality; the existence of prior equality work outside the inspected sources has not been excluded.
* Searches for the published title and problem wording, author names, cactus and block graph equality cases, and the 2026 follow-up did not surface a direct solution of both questions. The [Palomar registry log](verification/cactus-registry.log) records keyword searches at revision 2623 including cactus, annihilation, total domination, Jakovac, Bujtás, open packing and block graph. No matching entry was located in the returned results. This is a limited negative search, not a novelty certificate. Recheck recent papers, deposits, registry entries and active work before considering release.

## Exact Lean source for definitions

Commit [8d74a57aadafa82413b97f04af34c2b363427eef](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph), Apache-2.0. From the SimpleGraph directory use:

* [Domination.lean](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean), lines 82–83, 86–89 and 92–93;
* [Degrees.lean](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean), lines 43–44;
* [AnnihilationNumber.lean](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/AnnihilationNumber.lean), lines 31–38.

The [alignment receipt](verification/cactus-align.log) records whole-file SHA-256 hashes, equality of the five relevant definitions, copied challenge predicate fragments and the five public declaration headers. The cactus and block problems themselves are journal questions. Their new statements are not represented as previously formalized conjectures in that repository.
