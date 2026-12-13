#!/usr/bin/env python3
"""Independent, finite arithmetic checks for the public release. No Lean claims."""
from itertools import combinations
from math import isqrt

if not __debug__:
    raise SystemExit("Run without optimization; these checks use assertions.")

BLOCK = [(0,4),(0,5),(1,5),(1,6),(1,8),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,7)]
SMALL402 = [(0,v) for v in (1,2,3,4,5,6)] + [(1,v) for v in (7,8,9,10)] + [
    (2,3),(2,7),(3,7),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(9,10),
]

def adj(n, edges):
    a = [set() for _ in range(n)]
    for u,v in edges:
        assert u != v and v not in a[u] and 0 <= u < n and 0 <= v < n
        a[u].add(v)
        a[v].add(u)
    return a

def connected(a):
    reach = {0}
    while True:
        more = reach | set().union(*(a[u] for u in reach))
        if more == reach:
            return len(reach) == len(a)
        reach = more

def dominates(a, picked, exempt=frozenset()):
    return all(v in picked or v in exempt or len(a[v] & picked) >= 2
               for v in range(len(a)))

def minimum(n, pred):
    hits = [k for k in range(n+1) for s in combinations(range(n), k) if pred(set(s))]
    return min(hits)

def edges_have_square_face(brick):
    for a,b in combinations(brick,2):
        z = a*a+b*b
        assert isqrt(z)**2 == z

block = adj(9, BLOCK)
assert minimum(9, lambda s: dominates(block, s, {0})) == 5

for k in (2,3,4,7,12):
    n = 9*k+4
    p,q,l,r = range(9*k,n)
    edges = [(9*i+a,9*i+b) for i in range(k) for a,b in BLOCK] + [
        (9*i,hub) for i in range(k) for hub in (p,q)] + [(p,l),(q,r)]
    assert len(edges) == 14*k+2
    a = adj(n, edges)
    assert connected(a)
    deg = list(map(len,a))
    A = {v for v in range(n) if deg[v] == min(deg)}
    A2 = {v for v in range(n) if deg[v] == 2}
    NA = set().union(*(a[v] for v in A))
    NA2 = set().union(*(a[v] for v in A2))
    X = {v for v in range(n) if len(a[v] & NA) == 1}
    assert A == X == {l,r} and min(deg) == 1
    assert all(not (a[v] & NA2) for v in NA2)
    dom = {l,r} | {9*i+j for i in range(k) for j in (0,1,2,3,4)}
    assert dominates(a, dom) and len(dom) == 5*k+2
    # Both leaves are forced; each block demands five even with its port exempted.
    for i in range(k):
        assert all(a[9*i+j] <= set(range(9*i,9*i+9)) for j in range(1,9))
        assert a[9*i] - set(range(9*i,9*i+9)) == {p,q}
    match = [(9*i+u,9*i+v) for i in range(k) for u,v in ((0,4),(1,5),(2,7),(3,6))]+[(p,l),(q,r)]
    assert len({v for uv in match for v in uv}) == 2*len(match)
    assert all(v in a[u] for u,v in match) and len(match) == 4*k+2
    # Every matching uses at most two hub edges and at most four edges per nine-point block.
    assert len(dom) - len(match) - len(X) == k-2
    if k == 3:
        assert (n,len(edges),len(dom),len(match),len(A),len(X)) == (31,44,17,14,2,2)
        print("PASS #392f/#392e witness: 31 vertices, 44 edges; 17 > 14+0+2")

a = adj(11,SMALL402)
assert connected(a) and len(SMALL402) == 20
deg = list(map(len,a))
lo,hi = ({v for v,d in enumerate(deg) if d==b} for b in (min(deg),max(deg)))
I = sum(not(a[v] & lo) for v in lo)
X = sum(len(a[v] & hi)==1 for v in range(11))
gamma_t = minimum(11,lambda s: all(a[v] & s for v in range(11)))
gamma_2 = minimum(11,lambda s: dominates(a,s))
assert (I,X,gamma_t,gamma_2) == (0,0,2,5)
assert (47-7)//4 == 10 and (47-12)//2 == 17
print("PASS #402: exhaustive 11-vertex witness (gamma_2, RHS)=(5,4); 47-vertex comparison 10 vs 17")

edges_have_square_face((44,117,240))
edges_have_square_face((85,132,720))
assert 44//2 == 2*11 and 85 == 5*17 and isqrt(44**2+117**2)==125
print("PASS Euler-brick example boundaries (not a substitute for the universal Lean proof)")
