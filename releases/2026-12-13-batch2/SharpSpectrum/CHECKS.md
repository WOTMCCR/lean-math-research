# Executable witnesses and independent numerical checks

These programs are optional diagnostics, never trust assumptions of the formal proof. The script constructs a single realizing graph up to permutation of vertex labels. Python 3.11+ and a C++17 compiler with GCC-style builtins were used. No graph library or solver is required.

## Constructing a realization

~~~sh
python3 checks/realize.py 1 1 1 2 2 2 2 2 3
python3 checks/realize.py
~~~

The first command outputs edges of one sharp realization or reports its nonexistence in the theorem's order range. The second checks the complete positive profile grid for 3≤n≤10, then every positive host degree partition of orders two through eleven, all ranks 0 through the host order and three extension lengths. It verifies simplicity, connectedness and degrees directly. Total domination is optimized by enumerating subsets on all small grid witnesses and stress witnesses of order at most 14. Finally it compares rank elimination with a separate enumeration of the numerical parameters through order 1,024. [Receipt](verification/spectrum-realize.log): 59,278 small profiles, 11 admitted; 2,931 further constructed witnesses.

## Direct optimization versus existential degree profiles

The [C++ diagnostic](checks/profiles.cpp) computes both invariants on actual graphs, aggregates verdicts by the sorted degree multiset, and then checks **all** multisets of the relevant length with entries 1 to n−1, including those that are not graphical. The necessary and sufficient condition must match whether a sharp graph occurred for that multiset. It also checks the stronger degree-two bounds. Do not define NDEBUG.

Obtain [Brendan McKay's connected graph6 files](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) separately. Their exact digests are in the [run receipt](verification/spectrum-profiles.log).

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror checks/profiles.cpp -o profiles
for f in graph8c.g6 graph9c.g6 graph10c.g6.gz; do
  curl -fsSL "https://users.cecs.anu.edu.au/~bdm/data/$f" -o "$f"
done
sha256sum graph8c.g6 graph9c.g6 graph10c.g6.gz
{ cat graph8c.g6 graph9c.g6; gzip -dc graph10c.g6.gz; } | ./profiles
~~~

This includes all 1,893,730 connected labelled graphs on 3 to 7 vertices by direct generation and 11,988,768 connected input graphs of orders 8 to 10 up to isomorphism via the supplied data. The 13,882,498 inputs are not uniformly labelled or uniformly unlabelled. The larger-order completeness claim is conditional on the catalogues. We used actual permutations to compute automorphism group sizes for sharp representatives of orders 8–10 only. These yield labelled positive counts 0, 201,600 and 4,717,440, respectively.

The first multiset admitting both sharp and nonsharp realizations in this range occurs at order nine. Of the admitted multisets at orders nine and ten, one of two and two of four are mixed. In particular, even a completely specified multiset need not determine sharpness. Counting diagnostics do not claim a Lean-checked general enumeration formula.
