"""Witness generator for SharpSpectrum.degree_sequence. Positive multisets, n>=3.
Input on the command line: one or more degree entries, separated by spaces.
With no entries run finite cross-checks; the formal proof does not depend on this script.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, chain
from heapq import heappush, heappop, heapify
import sys

def build(D):
    n=len(D)
    if n<3 or min(D)<=0: return None
    s=sum(D); l=D.count(1); t=D.count(3)
    if s%2: return None
    r=s//2+1-n
    edges=[]
    def walk(lst): edges.extend(zip(lst,lst[1:]))
    if r==1 and not l and n%4:
        walk([*range(n),0])
    elif r==2 and not l and t==2 and n%4==2 and n>=10:
        walk([0,1]); walk([0,2,3,4,5,1]); walk([0,*range(6,n),1])
    else:
        x=n-3*l-7*r; h=l+r
        if r<0 or r>t or h<2 or x<0 or x%4: return None
        d=x//4
        f=Counter(D)
        f.subtract({1:l,2:l+5*r+4*d,3:r})
        assert not any(v<0 for v in f.values())
        host=[a-1 for a in sorted(f.elements())]
        assert len(host)==h and min(host)>0 and sum(host)==2*h-2
        leaves=[i for i,a in enumerate(host) if a==1]; heapify(leaves)
        code=[i for i,a in enumerate(host) for _ in range(a-1)]
        for i in code:
            z=heappop(leaves)
            edges.append((i,z))
            host[i]-=1
            if host[i]==1: heappush(leaves,i)
        assert len(leaves)==2
        edges.append(tuple(leaves))
        for i in range(h):walk([i,h+i,2*h+i])
        k=3*h
        x,y=2*h,h
        for _ in range(d):
            walk([x,k,k+1,k+2,k+3])
            x,y=k+3,k+2
            k+=4
        for i in range(r):
            if i: x,y=2*h+i,h+i
            walk([x,k,k+1,k+2,k+3,y])
            k+=4
        assert k==n
    return sorted((min(u,v),max(u,v)) for u,v in edges)

def certify(D,E,brute=True):
    n=len(D)
    assert len(E)==len(set(E))
    nb=[set() for _ in D]
    for x,y in E:
        assert 0<=x<y<n
        nb[x].add(y); nb[y].add(x)
    assert sorted(map(len,nb))==sorted(D)
    reached=set(); todo=[0]
    while todo:
        x=todo.pop()
        if x in reached:continue
        reached.add(x);todo.extend(nb[x]-reached)
    assert len(reached)==n
    if brute:
        a=max(i for i in range(n+1) if sum(sorted(D)[:i])<=len(E))
        g=next(len(U) for U in chain.from_iterable(combinations(range(n),k) for k in range(n+1)) if all(not N.isdisjoint(U) for N in nb))
        assert g==a+1==(len(E)+D.count(1))//2+1

def test():
    seq=admit=0
    for n in range(3,11):
        for D in combinations_with_replacement(range(1,n),n):
            E=build(D); seq+=1
            if E is not None: certify(D,E); admit+=1
    print('Full small profile grid, followed by direct witness optimization:',seq,'multisets,',admit,'positive')
    examples=0
    for b in range(2,12):
        def partitions(x,front=1,p=()):
            if x==0:yield p
            for q in range(front,x+1):yield from partitions(x-q,q,p+(q,))
        for parts in partitions(b-2):
            for r in range(b+1):
                for d in (0,1,4):
                    l=b-r
                    D=[1]*l+[3]*r+[2]*(l+5*r+4*d)+[x+2 for x in parts]+[2]*(b-len(parts))
                    certify(D,build(D),brute=len(D)<=14)
                    examples+=1
    print('Host degree partitions, ranks, extension lengths:',examples,'witnesses structurally checked; n<=14 optimized')
    bound=1024
    spectra=[set() for _ in range(bound+1)]
    for n in range(3,bound+1):
        if n%4:spectra[n].add(1)
        if n>=10 and n%4==2:spectra[n].add(2)
    for r in range(bound//7+1):
        for l in range(max(0,2-r),(bound-7*r)//3+1):
            for n in range(3*l+7*r,bound+1,4):spectra[n].add(r)
    for n in range(3,bound+1):
        predicted={r for r in range(2,n//7+1) if n-7*r not in (1,2,5)}
        if n>=6 and n not in (7,8,11):predicted.add(0)
        if n not in (4,8,12):predicted.add(1)
        if n==10:predicted.add(2)
        assert spectra[n]==predicted
        if n>=11: assert max(predicted)==n//7-(n%7 in (1,2,5))
    print('PASS: rank formula and maximum through order',bound)

if __name__=='__main__':
    if len(sys.argv)==1:test()
    else:
        D=list(map(int,sys.argv[1:]))
        e=build(D)
        if e is None:print('No sharp realization in the stated order range.')
        else:
            certify(D,e,brute=len(D)<=16)
            print('Edges on labels 0 to',len(D)-1,'(realization up to permuting degrees):')
            for x,y in e:print(x,y)
