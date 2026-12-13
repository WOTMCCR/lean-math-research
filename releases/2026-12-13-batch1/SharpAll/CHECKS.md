# Reproducing the structural diagnostics

The mathematical certificate is the Lean proof; the code in checks/ is not part of the kernel's trust base. All runs below are local and deterministic.

## Recognition versus direct optimization

Compile without disabling assertions:

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror checks/recognize.cpp -o recognize
python3 checks/large.py ./recognize
./recognize </dev/null
~~~

The last command enumerates *every labeled simple graph* of orders two through seven internally and tests each connected one. For the larger graph6 scan obtain [Brendan McKay's graph data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) separately. Check their hashes against the receipt before testing:

~~~sh
for f in graph8c.g6 graph9c.g6 graph10c.g6.gz; do
  curl -fsSL "https://users.cecs.anu.edu.au/~bdm/data/$f" -o "$f"
done
sha256sum graph8c.g6 graph9c.g6 graph10c.g6.gz
{ cat graph8c.g6 graph9c.g6; gzip -dc graph10c.g6.gz; } | ./recognize
~~~

[Run record](verification/sharp-recognizer.log). There were 1,893,731 connected labeled graphs of orders 2–7, and 11,988,768 inputs of orders 8–10 from the McKay connected-graph files up to isomorphism. All 13,882,499 **input graphs** agreed with direct optimization. The 800 positives comprise 363 trees, 435 cycles, one tree-with-cycle replacement and one exceptional theta. These are not counts of nonisomorphic graphs across the entire range. Of the tested inputs, 399,071 were classified as nontrivial quasi-trees by deleting one vertex and checking edge count plus connectivity. For such positive inputs the one-step restriction was also checked (437 inputs). Data completeness beyond order seven is conditional on the input catalogue.

The structural routine uses no optimizer. The test harness separately sorts the degrees, computes the feasible prefix, and exhausts candidate subsets in increasing cardinality until it finds a total dominating set. It skips no connected input by a conjectural bound. Candidate sizes begin at two because a single selected vertex cannot dominate itself in a simple graph. Input syntax, lengths and connectivity of the catalogue records are checked. The total domination and annihilation calculations are not used to select branches of the recognizer.

## Using the recognizer on one graph

~~~sh
printf '6 5\n0 1\n1 2\n2 3\n3 4\n4 5\n' | ./recognize --edges
~~~

Supply n and m followed by m distinct undirected edges on the integers 0,…,n−1. Reject invalid, disconnected or trivial input with exit 2. Successful graph input prints its class, with cycle reductions and marks when relevant, or the three arm lengths for the exceptional family. The orientation of a retained edge may change the concrete mark list, not the mathematical answer. The [additional tests](verification/large.log) include two invalid cases, the published two-cycle path example and a different vertex-identification construction, and positive and negative examples with over 100,000 vertices. Their certificate consistency checks do not claim exhaustive optimization on large inputs.

## Arm and extension tests

~~~sh
python3 checks/theta-audit.py
~~~

[Receipt](verification/sharp-theta.log): binary arm words; 546 triples of path lengths through fourteen; single-chord, leaf, and mixed-extension diagnostics. The finite sample includes both parity classes from the proof. These checks do not establish the universal theorem by enumeration.
