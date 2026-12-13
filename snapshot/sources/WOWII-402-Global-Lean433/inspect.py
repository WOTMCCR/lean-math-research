#!/usr/bin/env python3
"""Check the source pins, mechanically compare both theorem statements, and recompute examples."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from collections import Counter
import sys,re
if not __debug__:raise SystemExit('Use Python without -O')
base=Path(__file__).resolve().parent
fc=Path(sys.argv[1])
target='FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean'
pins={
 'lean-toolchain':'3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71',
 'lake-manifest.json':'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9',
 target:'3fd1a5d4dbba1e1e89025d9e8398eebf41d6e1eb0bf40ac962acb980f9811603',
 'FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean':
   '280c9718798d667f2e08836455f16e61821f2002b17a84c8d5f4f58020c53b34'
}
for name,h in pins.items():assert sha256((fc/name).read_bytes()).hexdigest()==h,name
def norm(s):return ' '.join(s.split())
up=(fc/target).read_text()
ctx=up.split('variable ')[1].splitlines()[0].replace('Type*','Type')
sig=up.split('theorem conjecture402 ')[1].split(' := by')[0]
sig=sig.replace(' (h : G.Connected)\n    (hn : 2 < Fintype.card α) :',', G.Connected → 2 < Fintype.card α →')
expected=norm('¬ (∀ '+ctx+' '+sig+')')
bodies=[]
for mod in ['Graph402','Direct402']:
 src=(base/(mod+'.lean')).read_text()
 neg=src.split('theorem not_conjecture402 :')[1].split(' := by')[0]
 assert norm(neg)==expected,(expected,norm(neg))
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx|run_tac|run_cmd)\b',src)
 bodies.append(src[src.index('set_option autoImplicit'):])
 print('PASS',mod,sha256(src.encode()).hexdigest())
assert bodies[0]==bodies[1]
extra=(base/'Envelope402.lean').read_text()
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx|run_tac|run_cmd)\b',extra)
assert extra.startswith('import Graph402\n')
print('PASS Envelope402',sha256(extra.encode()).hexdigest())
print('PASS: source pins and exact negation after opening binders at Type 0.')
def audit(label,n,edges,expect):
 V=set(range(n));N=[set() for _ in V]
 for x,y in edges:
  assert x!=y and y not in N[x]
  N[x].add(y);N[y].add(x)
 reached={0}
 for _ in V:reached|=set.union(*(N[i] for i in reached))
 assert reached==V
 lo=min(map(len,N));hi=max(map(len,N))
 A={x for x in V if len(N[x])==lo};B={x for x in V if len(N[x])==hi}
 I=sum(not(N[x]&A) for x in A);X=sum(len(N[x]&B)==1 for x in V)
 masks=[sum(1<<j for j in N[i]) for i in range(n)]
 t=Counter();g=Counter()
 for s in range(1<<n):
  if all(m&s for m in masks):t[s.bit_count()]+=1
  if all(s>>i&1 or (m&s).bit_count()>=2 for i,m in enumerate(masks)):g[s.bit_count()]+=1
 data=lo,hi,I,X,min(t),min(g)
 assert data==expect,(label,data,expect)
 print(f'{label}: n={n} edges={len(edges)} subsets={1<<n} min={lo} max={hi} I={I} X={X}'
       f' total={min(t)} gamma2={min(g)} gap={min(g)-2*(I+X+min(t))}'
       f' feasible_total={sum(t.values())} feasible_gamma2={sum(g.values())}')
def eleven():
 es=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,7),(1,8),(1,9),(1,10),
    (2,3),(2,7),(3,7),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(9,10)]
 audit('Eleven',11,es,(2,6,0,0,2,5))
def clique(k):
 n=4*k+5
 es=[(0,1),(0,2)]
 es.extend((i,j) for i,j in combinations([1,2]+list(range(3+2*k,n)),2) if (i,j)!=(1,2))
 for i in range(k):
  x=3+2*i;es.extend([(0,x),(0,x+1),(x,x+1)])
 audit('Root',n,es,(2,2*k+3,0,0,2,k+3))
def linear(k,m):
 n=2*k+m+4
 es=[(0,1),(0,2),(0,3)]
 for j in range(4,m+4):es.extend([(1,j),(2,j)])
 for j in range(m+4,n,2):es.extend([(0,j),(j,j+1),(1,j+1),(2,j+1)])
 audit('Linear',n,es,(1,k+m+1,1,0,2,k+3))
eleven()
for k in (1,2,3):clique(k)
for k,m in [(0,3),(2,3),(4,3),(5,4)]:linear(k,m)
def even(k):
 n=2*k+8
 es=[(0,1),(0,2),(0,4),(1,2),(1,3),(2,3),(1,5),(3,5),(1,6),(2,6),(3,6),(0,7),(2,7),(3,7)]
 for i in range(8,n,2):
  es.extend([(i,j) for j in (1,2,3,i+1)]+[(0,i+1)])
 audit('Even',n,es,(1,k+5,1,0,2,k+4))
for k in range(6):even(k)
print('PASS: independent exhaustive subset checks.')
