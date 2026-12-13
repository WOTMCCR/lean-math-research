#!/usr/bin/env python3
"""Audit the upstream pins, the logical negation and an independent finite model."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
import sys,re
base = Path(__file__).resolve().parent
fc = Path(sys.argv[1])
target = 'FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean'
pins = {
    'lean-toolchain': '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71',
    'lake-manifest.json': 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9',
    target: '2cbf0353ab7ba20b625967a98129a233b88f5b345dd4be524279fdb0c50cdc01',
    'FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean':
       '280c9718798d667f2e08836455f16e61821f2002b17a84c8d5f4f58020c53b34',
    'FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean':
       'ef93c2064d94c4d5a971a2fdf3bd6978e8b60e4c10eab47ac14679c4ff267bf3',
}
for p,h in pins.items():
    assert sha256((fc/p).read_bytes()).hexdigest() == h, p
def norm(s): return ' '.join(s.split())
up = (fc/target).read_text()
context = up.split('variable ')[1].splitlines()[0].replace('Type*','Type')
sig = up.split('theorem conjecture392f ')[1].split(' := by')[0]
sig = sig.replace(' (h : G.Connected)\n    (hn : 2 < Fintype.card α) :',', G.Connected → 2 < Fintype.card α →')
expected = norm('¬ (∀ ' + context + ' ' + sig + ')')
problems = []
for mod in ['Graph392','Direct392']:
    src=(base/(mod+'.lean')).read_text()
    neg=src.split('theorem not_conjecture392f :')[1].split(' := by')[0]
    assert norm(neg)==expected, (expected, norm(neg))
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx)\b',src)
    problems.append(src[src.index('set_option autoImplicit'):])
    print('PASS',mod,sha256(src.encode()).hexdigest())
assert problems[0]==problems[1]
print('PASS pinned upstream; explicit negation at Type 0, opening the binders only')
E = [(0,4),(0,5),(1,5),(1,6),(1,8),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,7)]
def build(n,edges):
    nb=[set() for _ in range(n)]
    for x,y in edges:
        assert x!=y and y not in nb[x]
        nb[x].add(y); nb[y].add(x)
    return nb
N=build(9,E)
ok=[set(S) for size in range(10) for S in combinations(range(9),size)
    if all(x in S or len(set(S)&N[x])>=2 for x in range(1,9))]
assert min(map(len,ok))==5
print('PASS local block: exempt 0, all 512 subsets tested, feasible:',len(ok),'minimum:',min(map(len,ok)))
for b in (3,5,17):
    n=4+9*b
    edges=[(0,2),(1,3)]
    selected={2,3}
    M=[(0,2),(1,3)]
    for i in range(b):
        r=4+9*i
        edges.extend([(0,r),(1,r)]+[(r+x,r+y) for x,y in E])
        selected.update(range(r,r+5))
        M.extend((r+x,r+y) for x,y in [(0,4),(1,5),(2,7),(3,6)])
    N=build(n,edges); V=set(range(n))
    reach={0}
    for _ in range(n):
        reach.update(set().union(*(N[x] for x in reach)))
    assert reach==V
    Ad={x for x in V if len(N[x])==min(map(len,N))}
    A2={x for x in V if len(N[x])==2}
    R=set().union(*(N[x] for x in A2))
    S=set().union(*(N[x] for x in Ad))
    X={x for x in V if len(N[x]&S)==1}
    assert X==Ad=={2,3} and S=={0,1} and len(R)==3*b
    assert all(not(N[x]&R) for x in R)
    assert all(len(N[x]&selected)>=2 for x in V-selected) and len(selected)==5*b+2
    assert len({x for e in M for x in e})==2*len(M)
    assert all(y in N[x] for x,y in M) and len(M)==4*b+2
    assert all(x<2 or y<2 or (x>=4 and y>=4 and (x-4)//9==(y-4)//9) for x,y in edges)
    assert len(selected)>len(M)+len(X)
    print('PASS k=%d, n=%d, edges=%d, gamma2=%d, matching=%d, matching_R=0, X=2, gap=%d'
          %(b,n,len(edges),len(selected),len(M),len(selected)-len(M)-len(X)))

