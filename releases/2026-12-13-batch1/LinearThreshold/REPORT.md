# Linear uniform hypergraphs violating the transversal bound at every uniformity from 33 onward

**Private research manuscript, 13 December 2026.** The three claims below have Lean 4 proofs in this directory. The [verification receipt](VERIFICATION.md) distinguishes ordinary kernel validation, separate checkers, automated review and the protected registry process. This is not a public registration or a claim of priority.

## Problem and results

A finite hypergraph here consists of a finite vertex set and a family of distinct subsets called edges. Write $n$ and $m$ for its vertex and edge counts. A transversal meets every edge; $\tau$ is the least cardinality of one. *Linear* means that two distinct edges intersect in at most one point. A hypergraph is $k$-uniform if every edge contains $k$ vertices, and $r$-regular if each vertex lies in $r$ edges. A parallel class partitions the vertices into edges; a resolution partitions the edges into parallel classes.

Henning and Yeo's [2018 preprint, Problem 1 and Conjecture 2, p. 7](https://arxiv.org/pdf/1802.01825#page=7) asks for the least $k$ for which a linear $k$-uniform hypergraph can have $(k+1)\tau>n+m$. Their Theorem 8 gives $5\le k_{\min}\le166$. Their [2021 lower bound on linear Tuza constants](https://doi.org/10.1016/j.dam.2021.07.004) implies $k_{\min}\le60$; see [source notes](SOURCES.md).

**Theorem 1 (every uniformity; LinearTransversals.every_k_from_33).** For every integer $k\ge33$ put
$$
r=\min\{\lfloor k/2\rfloor,\lfloor(k+26)/3\rfloor\}.
$$
For arbitrarily large $M$ there is a resolvable, linear, $r$-regular, $k$-uniform hypergraph with $n=kM$, $m=rM$, satisfying
$$
245(k+1)\tau>246(n+m).
$$
In particular the best universal bound $q_k$ on $\tau/(n+m)$ for linear $k$-uniform hypergraphs satisfies $q_k>246/[245(k+1)]$ for every $k\ge33$. The same lower bound holds even if one restricts to these regular, resolvable examples.

This proves **$k_{\min}\le33$**, not equality. Together with the known small-uniformity results the interval is $5\le k_{\min}\le33$. The argument does not decide any $k$ in $5,\dots,32$. It does not presume that the existence of counterexamples is monotone in $k$. It is an existence proof, not an efficient algorithm, a list of explicit incidence matrices, or a claim about connected examples.

**Theorem 2 (explicit scales at the endpoint; LinearTransversals.resolvable_33).** For every integer $N\ge 2^{26}$ the conclusion for $k=33$ holds with $M=170N$ and $r=16$. Thus $n=5610N$, $m=2720N$, and $\tau>246N$. Equivalently,
$$
\frac{\tau}{n+m}>\frac{123}{4165}=\frac{1}{34}+\frac{1}{8330}.
$$

**Theorem 3 (finite criterion; LinearTransversals.finite_criterion).** Let $k>1$, $r\ge1$, $n=kM$, $0\le t\le n$ and $2rk^2\le K<n$ be integers. Set $L=2(1+n^2)^K$. If nonnegative integers $a,b$ satisfy
$$
\left[L\big((a+b)^k-b^k\big)^M\right]^r
 < {n\choose t}^{r-1}\left(a^t b^{n-t}\right)^r,
$$
there exists a resolvable, linear, $r$-regular, $k$-uniform hypergraph with $m=rM$ edges and $\tau>t$. The Lean statement uses $r=d+1$. All three statements quantify over *every* transversal, avoiding any convention for a minimum over an empty family of sets. In these nonempty finite instances the full vertex set is a transversal.

## 1. Maintaining linearity at polynomial cost

The use of independent random partitions to generate regular uniform hypergraphs is not new; compare [Henning and Yeo (2024), Theorem 21](https://findresearcher.sdu.dk/ws/portalfiles/portal/263877160/jgt.23051.pdf#page=11). We count only choices that preserve linearity and retain a sharp weighted count of the transversals that survive. This is a finite double-counting argument, with no limit interchange or probabilistic independence assumption after conditioning. Switching arguments in the enumeration of linear hypergraphs have substantial precedents; [the references](SOURCES.md) describe the distinction.

Use the vertex set $V=I\times J$ with $|I|=M$ and $|J|=k$. A permutation $p$ induces the parallel class of fibers of $v\mapsto(pv)_1$. Each row has $k$ vertices. Given $j<r$ previously chosen classes, call a pair of **distinct** vertices forbidden if they share an old row. The forbidden relation is symmetric, and each vertex has at most $q=jk$ forbidden neighbors. A new permutation is legal if its rows contain no forbidden pair.

For $p$, let $b(p)$ be the number of **ordered** forbidden pairs sharing one of its rows. Write $U$ for the set of all permutations. A fixed ordered pair $(x,y)$ with $x\ne y$ shares a row in at most $k|U|/n$ permutations. Indeed, for fixed $x$ the count is the same for every $y\ne x$, by interchanging inputs. The count for $y=x$ is at least as large, while the sum over all $y$ is $k|U|$. As there are at most $nq$ ordered forbidden pairs,
$$
\sum_{p\in U} b(p)\le kq|U|.
$$
Since $K\ge 2kq$, at least half the permutations have $b(p)\le K$.

If $b(p)>0$, take a forbidden pair $(x,y)$ in one row. Exclude (i) all rows containing a forbidden neighbor of $x$ and (ii) all forbidden neighbors of any member of the current row of $x$. These two unions involve at most $2kq<n$ vertices. Choose $z$ outside them. The row of $x$ was excluded by $y$, so $z$ is in a different row. Interchange the images of $x$ and $z$. The two exclusions ensure respectively that $x$ and $z$ each acquire no new forbidden row-mate; all pairs not involving either point are unaffected. The old bad pair $(x,y)$ is gone. The integer $b(p)$ strictly decreases.

Let $U_h=\{p:b(p)\le h\}$. Because the interchange is an involution, every member of $U_{h+1}$ is in $U_h$ or obtained from a member of $U_h$ by one of at most $n^2$ input interchanges. Consequently
$$
|U|\le 2|U_K|\le 2(1+n^2)^K|U_0|=L|U_0|.
$$
This estimate is deliberately coarse but polynomial in $n$ for fixed $k,r,K$. It does not delete any edge, introduce any exceptional vertex or change the target transversal size. See WestBasics, WestSwitch and WestLegal.

## 2. Averaging and exact weights

Let $C={n\choose t}$. Write $B$ for the number of $t$-sets meeting every row of the canonical partition. For any fixed $t$-set $D$, exactly a fraction $B/C$ of all permutations send $D$ to a set meeting every canonical row: the action is transitive, and each permutation bijects the family of all $t$-sets with itself. For any current family of $s$ surviving sets the sum, over all permutations, of the number surviving one more class is $|U|sB/C$. Restricting that sum to legal permutations cannot increase it. They number at least $|U|/L$, so some legal permutation leaves at most $LsB/C$ survivors. This is an averaging argument over a changing legal set, not an assumption that legality and survival are independent.

Starting at $s=C$ and iterating $r$ times yields at most $(LB)^r/C^{r-1}$ survivors. Legal permutations cannot repeat an earlier class since rows have size at least two. All distinct class rows intersect in at most one point, so all $rM$ edges are distinct and each vertex is in precisely $r$ of them.

For the canonical count, assign a nonempty subset $Y\subseteq J$ of a row weight $a^{|Y|}b^{k-|Y|}$ and the empty subset weight zero. The total row weight is $(a+b)^k-b^k$. Each valid $t$-set gives a distinct tuple of nonempty row subsets with product weight $a^t b^{n-t}$. Hence
$$
B a^t b^{n-t}\le\big((a+b)^k-b^k\big)^M.
$$
The strict hypothesis of Theorem 3 implies $(LB)^r<C^{r-1}$, so no $t$-set survives. Every smaller set can be extended to a $t$-set and therefore is not a transversal either. This proves Theorem 3. See WestOrbit, WestWeights, WestSelect, WestGeometry and WestApply.

## 3. A finite lower bound for the binomial coefficient

For $n=(u+v)N$ with $v>0$ the weighted sequence
$$
s_i={n\choose i}u^i v^{n-i}
$$
has a maximum at $i=uN$. This follows directly from
$s_{i+1}(i+1)v=s_i(n-i)u$ for $i<n$, by comparing the two multipliers on either side of $uN$. The sum of the $n+1$ terms is $(u+v)^n$. Therefore
$$
(u+v)^n\le(n+1){n\choose uN}u^{uN}v^{vN}.
$$
The formal proof in WestMode also allows raising the chosen index up to $\lfloor n/2\rfloor$, by monotonicity of binomial coefficients on this range. No use of Stirling's formula or floating-point rounding is needed.

Suppose that for a chosen scale $N$ the bounds from Sections 2 and 3 give, with positive $F,Q$,
$$
B F^N\le H^N,\qquad Q^N\le(n+1)C W^N.
$$
The two sufficient tests we use are
$$
2H^r W^{r-1}\le F^r Q^{r-1},
\qquad
L^r(n+1)^{r-1}<2^N. \tag{1}
$$
Indeed, multiplying $(LB)^r$ by $(F^rQ^{r-1})^N$ and using the displayed bounds gives at most
$L^r(n+1)^{r-1}(H^rW^{r-1})^N C^{r-1}$. Apply (1) and cancel the positive factor. See West.exponential_test in WestNumbers.

## 4. Endpoint certificate

Take $r=16$, $K=34848$, $n=5610N$, $M=170N$, $t=246N$, $a=1$, $b=40$. In Section 3 choose $u=41$, $v=894$ and scale $6N$, giving
$$
H=(41^{33}-40^{33})^{170},\quad F=40^{5364},\quad
W=41^{246}894^{5364},\quad Q=935^{5610}.
$$
For a short exact integer certificate put
$$
A=(41^{33}-40^{33})/40^{33},\quad U=1640/935,\quad V=894/935.
$$
Then
$$
\frac{H^{16}W^{15}}{F^{16}Q^{15}}
=\left(40A^{11}U^{15}V^{327}\right)^{246} A^{14}V^{18}.
$$
Direct integer comparisons after clearing denominators give $40A^{11}U^{15}V^{327}\le1000/1013$, $2A^{14}V^{18}\le23$, and $23\cdot1000^{246}\le1013^{246}$. This proves the first inequality of (1) in small pieces. See WestCompression.

For $N\ge2^{26}$ take $z\ge0$ such that $2^{z+26}\le N<2^{z+27}$. Hence $n+1\le2^{z+40}$ and $L\le2^{1+2K(z+40)}$. The exponent controlling the left side of the second inequality in (1) is at most
$$
16[1+2K(z+40)]+15(z+40)
=44{,}606{,}056 + 1{,}115{,}151z
< 2^{26}(z+1) \le N.
$$
This proves Theorem 2 (WestNumbers, WestApply). The minimum scale stated here is sufficient, not asserted to be necessary.

## 5. All remaining uniformities

For $k\ge34$ select integers $P,T,b$ from the table. Here $P$ is the base number of rows, not the total number of classes. Put $U=kP$, $r=\min(\lfloor k/2\rfloor,\lfloor(k+26)/3\rfloor)$, and take $M=PN$, $n=UN$, $t=TN$ with $N$ a sufficiently large scale.

| $k$ | $P$ | $T$ | $r$ | $b$ |
|---|---:|---:|---:|---:|
| 34 | 15 | 22 | 17 | 37 |
| 35 | 11 | 16 | 17 | 35 |
| 36 | 15 | 22 | 18 | 36 |
| 37 | 11 | 16 | 18 | 37 |
| 38 | 4 | 6 | 19 | 39 |
| 39 | 6 | 9 | 19 | 39 |
| 40–51 | 2 | 3 | $\lfloor k/2\rfloor$ | $k$ |
| $\ge52$ | 2 | 3 | $\lfloor(k+26)/3\rfloor$ | $k$ |

Use the row weight $a=1$, the displayed $b$, and Section 3 with $u=T$, $v=U-T$. Thus
$$
H=((1+b)^k-b^k)^P,\quad F=b^{U-T},\quad
W=T^T(U-T)^{U-T},\quad Q=U^U.
$$
In each row $2T\le U$ and $246(k+r)P\le245(k+1)T$. For the unbounded range the latter follows from $3r\le k+26$ and $k\ge52$. The first test of (1) for the eighteen values $34\le k\le51$ is verified by direct integer evaluation in WestAll. The [small script](scripts/parameters.py) independently reproduces the finite calculations and auxiliary constants without floating point.

For the second test of (1) set $K=2rk^2$ and $p=(1+2K)r+r-1$. Choose an integer $s$ larger than $U$, $2p$, $K$, the requested lower bound on the scale, and 4. Set $N=2^s$. Then $UN+1\le2^{2s}$ and $L\le2^{2s(1+2K)}$, whence
$$
L^r(UN+1)^{r-1}\le 2^{2sp}\le 2^{s^2}<2^{2^s}=2^N.
$$
The inequality $s^2<2^s$ for $s\ge5$ follows by induction. This establishes arbitrarily large examples without invoking an asymptotic estimate as a black box (WestScale).

It remains to establish the first test of (1) for **all** $k\ge52$. For these $k$,
$$
4(k+1)^k\le 11 k^k,\qquad
18(2k-3)^{2k-3}\le(2k)^{2k-3}.
$$
For completeness, $(1+1/m)^{m+1}$ decreases for positive integers $m$. Its consecutive ratio is
$$
\frac{m+2}{m+1}\left(1+\frac1{m(m+2)}\right)^{-(m+1)}\le1,
$$
by Bernoulli's inequality and $(m+1)^2\ge m(m+2)$. Similarly $(1+3/m)^m$ increases: the ratio is
$$
\frac{m+4}{m+1}\left(1-\frac3{(m+1)(m+3)}\right)^m
\ge\frac{m+4}{m+1}\left(1-\frac{3m}{(m+1)(m+3)}\right)\ge1.
$$
The last numerator exceeds the corresponding denominator by 9. Check $4\cdot51^{51}\le11\cdot50^{51}$ and $18\cdot97^{97}\le100^{97}$ and apply the monotonicities. WestBernoulli proves the necessary integer inequalities by induction.

Here $P=2,T=3,b=k$. Squaring the first bound on removing $k^k$, and using the other bound for $W$, gives
$$
16H\le49k^3 F,\qquad 8\cdot18k^3 W\le27Q,\qquad 2304HW\le1323FQ.
$$
Writing $j=r-1=\lfloor(k+23)/3\rfloor$, the required estimate now follows from
$$
2\cdot49k^3\cdot1323^j\le16\cdot2304^j.
$$
Check $k=52,53,54$ directly. Increasing $k$ by three increases $j$ by one, and $1323(k+3)^3\le2304 k^3$ since $5(k+3)\le6k$ and $1323\cdot6^3\le2304\cdot5^3$. This proves the last estimate by induction in three residue classes (WestLarge). In detail,
$$
2\frac{H^rW^{r-1}}{F^rQ^{r-1}}
\le 2\frac{49k^3}{16}\left(\frac{1323}{2304}\right)^j\le1.
$$
Therefore $\tau>TN$; the displayed inequality for $T$ implies $245(k+1)\tau>246(n+m)$. The case $33$ follows from Theorem 2 by taking $N$ sufficiently large, as $r=16$ there. This proves Theorem 1 (WestClaim, WestAll, Solution).

## Interpretation and limits

The point is the simultaneous conclusion of linearity, resolvability, fixed regularity, a uniform strict margin and failure throughout the integer range starting at 33. It is not a proposed optimal asymptotic lower bound for $q_k$. Indeed the bound of Henning and Yeo has stronger asymptotic growth. The search did not settle whether smaller counterexamples are known in unindexed work. Our first numerical exploration of the single-row weighted estimate at $k=32$ did not make the exponent negative; failure of one estimate cannot rule out counterexamples.

This manuscript and the formalization were generated within an autonomous OpenAI GPT-6.3 Astra research run, commissioned by CCR (WOTMCCR). Human contribution was setting the research goals, scope and verification conditions. Mathematical derivation, code, prose, and the reported additional automated reviews are AI-assisted or AI-generated. No endorsement by the cited authors or independent human referee review is implied. No part of the proof depends on this text, external computation or a custom axiom.

