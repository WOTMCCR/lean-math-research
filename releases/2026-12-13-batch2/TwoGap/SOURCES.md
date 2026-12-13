# Source and scope notes

Research snapshot: 13 December 2026. The searches below identify relevant results, not a guarantee of first discovery.

* The [Graffiti.pc problem at REGS](https://www.dwest.web.illinois.edu/regs/2domann.html) records the original proposed universal additive-one bound. It has already been disproved.
* [Desormeaux, Henning, Rall and Yeo, Discrete Mathematics 319 (2014), 15–23](https://www.sciencedirect.com/science/article/pii/S0012365X13004792) covers trees. [Hua, Filomat 38(2) (2024), 637–643, Theorem 1.3](https://www.pmf.ni.ac.rs/filomat-content/2024/38-2/38-2-21-20290.pdf) proves the unicyclic case, [DOI](https://doi.org/10.2298/FIL2402637H). [Jakovac on block graphs](https://omr.fnm.um.si/wp-content/uploads/2019/01/2D-Annihilation-Block-5.pdf) treats a different class. These results are not asserted here as first discoveries.
* [Yue, Zhang, Zhu, Klavžar and Shi, Discrete Mathematics 343 (2020), 111707](https://www.sciencedirect.com/science/article/pii/S0012365X19303851), [author preprint](https://arxiv.org/pdf/1904.12141#page=3). Section 2 constructs graphs at rank $t\ge4$ with gap $\lceil t/3\rceil$. In particular $G(t;1,\ldots,1)$ has $7t+1$ vertices and $8t$ edges. Our matching chain has the same slope in rank, not the first unbounded gap. [Lemma 3.2(i)](https://arxiv.org/pdf/1904.12141#page=5) had already isolated the low cutoff of two via reduction. We give a direct paired-set estimate and combine it with a high-cutoff bound. [Problems 5.1–5.3](https://arxiv.org/pdf/1904.12141#page=13) ask for characterizations, not this envelope.
* [Caro and Pepper, Austral. J. Combin. 59, §5](https://ajc.maths.uq.edu.au/pdf/59/ajc_v59_p001.pdf) concerns different degree-sequence bounds. In particular do not conflate ordinary 2-domination with total domination, which imposes a condition on every vertex, or with independent domination.

**Search boundary.** The direct [Palomar searches](verification/twogap-palomar.log), revision 2642, covered “annihilation number”, “2-domination number”, “cyclomatic”, and the first result page for “2-domination”. The exact annihilation-number result found there addresses a different invariant. Web searches for the pair of invariants with “bicyclic”, “cycle rank”, “cyclomatic”, and “maximum difference”, together with the [independent review](verification/independent/review-final.md), did not locate this general sharp envelope. That is not evidence of exhaustive coverage or a registered priority date.

## Mathematical definitions

Apache-2.0 definitions are taken from [Formal Conjectures at 8d74a57](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph), SimpleGraph directory:

* [Domination.lean, lines 124–133](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean#L124-L133): the outside-set demand, decision instance and least-cardinality number.
* [Degrees.lean, lines 43–44](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean#L43-L44): the degree multiset.
* [AnnihilationNumber.lean, lines 31–38](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/AnnihilationNumber.lean#L31-L38): the multiset supremum.

These fragments were collected under pinned Mathlib imports. The theorem statements themselves are independent follow-up statements. No claim of inclusion in Formal Conjectures, Palomar, or any upstream database is made.

## Proposed external disposition

**Not submitted.** A future authorized submission would propose one Palomar project with the five named targets of comparator.json, in the mathematical order of [the report](REPORT.md). Mathematical description: “The maximum of the ordinary 2-domination number minus the annihilation number of a connected graph at each cycle rank $c$ is exactly $1+\lfloor c/3\rfloor$, witnessed at order $6c+2$.” Include all author, model, verification and source disclosures in formalization.yaml. First repeat the protected source workflow in a compatible environment, resolve any current metadata requirements and recheck priority. No external e-mail or speculative PR is proposed.
