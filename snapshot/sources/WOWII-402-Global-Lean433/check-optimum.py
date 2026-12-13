#!/usr/bin/env python3
"""Independent integer and explicit witness checks for Fine402.exact_maximum.
Not a lower-bound oracle: all lower bounds are proved separately in Lean.
"""
from math import isqrt
from hashlib import sha256
from collections import Counter
import sys
if not __debug__:raise SystemExit('Use Python without -O')

def formula(n):
    assert n>=50000
    q=isqrt(20*n); a=(q+5)//10
    gap=n+5*a*a-a*q
    fits=gap<=7
    ans=(2*n-q-3-int(not fits))//4
    p=2*n-4*ans
    assert q+3<=p<=q+7
    tight=p==q+3
    assert tight==(fits and (q+3)%4==(2*n)%4)
    assert all(t*q-5*t*t<=a*q-5*a*a for t in [a-1,a+1])
    return ans,q,a,gap,tight

def triad(n):
    ans,q,a,gap,tight=formula(n)
    assert tight
    r=a-1; k=(q+3-6*a)//2; l=(n-r-3*k-5)//2
    assert 5<=r<=min(k,l)
    assert n==r+3*k+2*l+5
    assert q+3==6*r+2*k+6
    assert k+2*l<=r*(r+2*k-2)
    assert r+k+l+3==ans+2*(r+1)
    return r,k,l

def graph(n):
    ans,q,a,gap,tight=formula(n)
    if not tight:
        print(f'n={n} q={q} a={a} gap={gap} t={ans} P={2*n-4*ans} basic family (see check-booster.py)')
        return
    r,k,l=triad(n)
    # u,z,w = 0,1,2. Hubs 3..r+2. Core i uses r+3+3i, followed by two side vertices.
    V=range(n)
    N=[set() for _ in V]
    def edge(x,y):
        assert x!=y and y not in N[x]
        N[x].add(y);N[y].add(x)
    edge(0,1);edge(0,2);edge(1,2);edge(3,4)
    hubs=range(3,r+3)
    T={0,*hubs}
    D={*T,1,2}
    spaces=[r+2*k-2]*r
    for i,h in enumerate(hubs):
        edge(h,1);edge(h,2)
        if i>=2:edge(h,0)
    for m in range(l):
        y=r+3+3*k+2*m
        i=r-1-m%r
        h=3+i
        edge(h,y);edge(h,y+1);edge(y,y+1)
        spaces[i]-=2;D.add(y)
    assert min(spaces)>=0 and sum(spaces)>=k
    slots=[3+i for i,s in enumerate(spaces) for _ in range(s)]
    for i,h in enumerate(slots[:k]):
        c=r+3+3*i
        edge(c,h)
        D.add(c)
        for t in (0,1):
            y=c+1+t
            edge(c,y);edge(y,0)
            for b in (0,1):
                if i==1-b and t==1:continue
                edge(y,1+b)
    for b in (0,1):
        x=n-2+b
        edge(x,0);edge(x,1+b);edge(x,r+4+3*b)
    assert all(N[x]&T for x in V) and len(T)==a
    assert all(x in D or len(N[x]&D)>=2 for x in V)
    assert len(D)-2*a==ans
    lo=min(map(len,N));hi=max(map(len,N))
    I={x for x in V if len(N[x])==lo}
    H={x for x in V if len(N[x])==hi}
    assert lo==2 and hi==r+2*k+2
    assert all(N[x]&I for x in I)
    assert H=={0,1,2} and all(len(N[x]&H)!=1 for x in V)
    seen={0};Q=[0]
    while Q:
        y=Q.pop()
        Q.extend(N[y]-seen)
        seen.update(N[y])
    assert len(seen)==n
    h=sha256()
    for x in V:
        for y in sorted(N[x]):
            if x<y:h.update(f'{x} {y}\n'.encode())
    print(f'n={n} q={q} a={a} gap={gap} r={r} k={k} l={l} delta={lo} Delta={hi} |T|={len(T)} |D|={len(D)} t={ans} P={2*n-4*ans} edges_sha256={h.hexdigest()}')

if __name__=='__main__':
    if len(sys.argv)>1:
        for n in map(int,sys.argv[1:]):graph(n)
    else:
        C=Counter()
        for n in range(50000,1000001):
            ans,q,a,gap,tight=formula(n)
            C[2*n-4*ans-q]+=1
            if tight:triad(n)
        print('Checked all 950001 orders in [50000, 1000000]. P-q histogram:',sorted(C.items()))
        for n in (50000,50102,50104,50106,50108,50301,50303,50305,50307,50309,50506,50709):graph(n)
