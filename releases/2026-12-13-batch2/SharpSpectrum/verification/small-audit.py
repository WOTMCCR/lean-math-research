from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from heapq import heapify, heappop, heappush
import gzip
import random, sys

def adj(n,edges):
    A=[0]*n
    for u,v in edges:
        assert 0<=u<n and 0<=v<n and u!=v and not (A[u]>>v&1)
        A[u]|=1<<v
        A[v]|=1<<u
    return A

def read_g6(line):
    n=line[0]-63
    bits=(b>>i&1 for b in (v-63 for v in line[1:]) for i in range(5,-1,-1))
    return adj(n, ((u,v) for v in range(n) for u in range(v) if next(bits)))

def tdom(A):
    @lru_cache(None)
    def rec(e):
        if not e: return 0
        f=e[0]
        vals=[]
        while f:
            bit=f&-f; f-=bit
            vals.append(1+rec(tuple(x for x in e if not (x&bit))))
        return min(vals)
    e=[]
    for x in sorted(set(A),key=lambda x:(x.bit_count(),x)):
        assert x
        if not any(y&x==y for y in e): e.append(x)
    return rec(tuple(e))

def graph_values(A):
    n=len(A)
    D=tuple(sorted(x.bit_count() for x in A))
    m,rem=divmod(sum(D),2); assert not rem and D[0]>0
    S=0; a=0
    for x in D:
        if S+x>m: break
        a+=1; S+=x
    return n,m,D.count(1),tdom(A),a,D

def condition(D):
    n,s,l,t=len(D),sum(D),D.count(1),D.count(3)
    r,odd=divmod(s+2-2*n,2)
    d,off=divmod(n-3*l-7*r,4)
    return min(D)>0 and (
        (s==2*n and l==0 and n%4!=0) or
        (s==2*n+2 and l==0 and n%4==2 and n>=10 and t==2) or
        (not odd and r>=0 and l+r>=2 and d>=0 and not off and t>=r))

def parameters(n,m,l):
    r=m+1-n
    return (r==1 and l==0 and n%4!=0) or (r==2 and l==0 and n%4==2 and n>=10) or (
        r>=0 and l+r>=2 and n>=3*l+7*r and (n-3*l-7*r)%4==0)

def ranks(n,r):
    return (r==0 and n>=6 and n not in (7,8,11)) or (
        r==1 and n not in (4,8,12)) or (r==2 and n==10) or (
        r>=2 and n>=7*r and n-7*r not in (1,2,5))

def rmax(n):
    q,s=divmod(n,7)
    return q-int(s in (1,2,5))

def small_graphs(path):
    atlas=Path(__file__).with_name('atlas.dat.gz')
    for spec in gzip.decompress(atlas.read_bytes()).decode().split('GRAPH ')[1:]:
        name,head,*body=spec.splitlines()
        n=int(head.split()[1])
        if n<3: continue
        A=adj(n,(tuple(map(int,line.split())) for line in body if line))
        seen=1; todo=1
        while todo:
            bit=todo & -todo;todo-=bit
            extra=A[bit.bit_length()-1] & ~seen
            seen|=extra;todo|=extra
        if seen.bit_count()==n:
            yield A,f'atlas-{name}'
    for n,count in [(8,11117),(9,261080)]:
        with (path/f'graph{n}c.g6').open('rb') as src:
            for g6 in src:
                if g6.startswith(b'>>'):g6=g6.removeprefix(b'>>graph6<<')
                if not g6.strip(): continue
                yield read_g6(g6.strip()),g6.strip().decode()

def realization(n,m,l,hostkind):
    r=m+1-n
    if r==1 and not l and n%4!=0: return adj(n,((i,(i+1)%n) for i in range(n)))
    if r==2 and not l and n%4==2 and n>=10:
        A=[(i,(i+1)%n) for i in range(n)]+[(0,5)]
        return adj(n,A)
    b=l+r
    assert b>=2 and (n-3*l-7*r)%4==0
    d=(n-3*l-7*r)//4
    rng=random.Random(10091+n+83*r+7*l+19*hostkind)
    if hostkind==0: P=[i for i in range(1,b-1)]
    elif hostkind==1: P=[0]*(b-2)
    else: P=[rng.randrange(b) for i in range(b-2)]
    M=[1]*b
    for p in P:M[p]+=1
    H=[i for i in range(b) if M[i]==1];heapify(H)
    E=[]
    for p in P:
        x=heappop(H); E.append((x,p));M[p]-=1
        if M[p]==1:heappush(H,p)
    E.append((heappop(H),heappop(H)))
    L=[]
    for i in range(b):
        y=b+2*i; x=y+1
        E += [(i,y),(y,x)]
        L.append((y,x))
    j=3*b
    for i in range(d+r):
        if i<d:
            k=rng.randrange(len(L)); y,x=L[k]
        else:
            k=rng.randrange(len(L)); y,x=L.pop(k)
        E += [(x,j),(j,j+1),(j+1,j+2),(j+2,j+3)]
        if i<d: L[k]=(j+2,j+3)
        else: E.append((j+3,y))
        j+=4
    assert j==n
    return adj(n,E)

def main(path):
    data=defaultdict(set); nonsharp={}
    count=defaultdict(int); profiles=defaultdict(set); sizes=defaultdict(set)
    for A,name in small_graphs(path):
        n,m,l,g,a,D=graph_values(A)
        count[n]+=1
        assert g<=a+D.count(2) and g<=a+1,(n,m,g,a,D,name)
        if g==a+1:
            assert condition(D) and parameters(n,m,l) and ranks(n,m+1-n)
            data[n].add(D); profiles[n].add((m,l)); sizes[n].add(m)
        elif D not in nonsharp: nonsharp[D]=(name,g,a)
    assert dict(count)==dict(zip(range(3,10),[2,6,21,112,853,11117,261080])),dict(count)
    print('all nonisomorphic orders 3-9:',sum(count.values()),dict(count))
    print('exact ranks per order 3-9:',{n:sorted(m+1-n for m in sizes[n]) for n in sorted(count)})
    checked=0
    for n in count:
        for D in combinations_with_replacement(range(n+2),n):
            checked+=1
            assert condition(D)==(D in data[n]),D
        for m in range(n*(n-1)//2+1):
            assert ranks(n,m+1-n)==(m in sizes[n]),(n,m)
            for l in range(n+1):
                assert parameters(n,m,l)==((m,l) in profiles[n]),(n,m,l)
    print('all candidate multisets entries 0..n+1, both directions, n<=9:',checked)
    print('same degrees can have nonsharp realizations:',[(D,nonsharp[D]) for D in sorted(set().union(*data.values()) & nonsharp.keys())][:6])
    cases=0
    for n in range(3,601):
        raw={0:[],1:[]}
        for r in range(n//7+3):
            available=any(parameters(n,n+r-1,l) for l in range(n+1))
            assert ranks(n,r)==available,(n,r)
            if available: raw[1].append(r)
        assert bool(raw[1])==(n not in (4,8))
        if n>=11: assert max(raw[1])==rmax(n)
        cases+=len(raw[1])
    print('coin/sizes/max projections n=3..600; attainable (n,r):',cases)
    print('PASS')

main(Path(sys.argv[1]))
