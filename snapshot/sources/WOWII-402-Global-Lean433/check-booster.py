#!/usr/bin/env python3
"""Independent, explicit check of the no-leaf near-extremal graphs.
Only the Lean statements certify the lower bounds; this script checks a feasible
set of each specified size, the graph invariants, and integer rounding.
"""
import math,sys,hashlib
if not __debug__:raise SystemExit('Use ordinary Python without -O.')

def tune(n):
    assert n>=500
    r=2*(math.isqrt(n//5)//2)
    a=next(a for a in range(12) if a%2==n%2 and n<=5*r*r+r+(2*r+2)*a)
    k=2*r+a-1
    l=(n-r-3*k-3)//2
    m=(r+2*k-4)//2
    assert r>=10 and 2<=k<=4*r and l>=r
    assert l+a//2<=r*m and 2*m+4==r+2*k
    assert r+3*k+2*l+3==n and 6*r+2*k+6<=math.isqrt(20*n)+7
    return r,k,l

def check(n):
    r,k,l=tune(n)
    V=range(n);N=[set() for _ in V]
    def edge(x,y):
        assert x!=y and y not in N[x]
        N[x].add(y);N[y].add(x)
    hubs=range(2,2+r)
    T={0,*hubs};D=T|{1}
    for u in hubs:
        edge(u,0);edge(u,1)
    for i in range(k):
        x=r+2+3*i
        D.add(x);edge(x,2+(i//2)%r)
        for y in (x+1,x+2):
            edge(y,0);edge(y,1);edge(y,x)
    for j in range(l):
        y=r+2+3*k+2*j
        u=2+r-1-j%r
        edge(y,y+1);edge(u,y);edge(u,y+1)
        D.add(y+1)
    edge(0,n-1);edge(1,n-1);edge(n-1,r+3)
    seen={0};todo=[0]
    while todo:
        x=todo.pop()
        todo.extend(N[x]-seen)
        seen.update(N[x])
    assert len(seen)==n
    lo=min(map(len,N));hi=max(map(len,N))
    A={x for x in V if len(N[x])==lo}
    H={x for x in V if len(N[x])==hi}
    assert lo==2 and hi==r+2*k+1 and H=={0,1}
    assert all(N[x]&A for x in A)
    assert all(len(N[x]&H)!=1 for x in V)
    assert len(T)==r+1 and all(N[x]&T for x in V)
    assert len(D)==r+k+l+2 and all(x in D or len(N[x]&D)>=2 for x in V)
    gap=len(D)-2*len(T)
    j=math.isqrt(20*n)
    assert 2*n-4*gap==6*r+2*k+6 and 2*n-j-7<=4*gap<=2*n-j
    h=hashlib.sha256()
    for x in V:
        for y in sorted(N[x]):
            if x<y:h.update(f'{x} {y}\n'.encode())
    print(f'n={n} r={r} k={k} l={l} delta={lo} Delta={hi} |T|={len(T)} |D|={len(D)} t={gap}'
          f' penalty={2*n-4*gap} floor_sqrt20n={j} allowable_gain={(2*n-j)//4-gap} edges_sha256={h.hexdigest()}')

if __name__=='__main__':
    if len(sys.argv)>1:
        for n in map(int,sys.argv[1:]):check(n)
    else:
        for n in range(500,100001):tune(n)
        print('Parameter checks passed for every n in [500,100000].')
        for n in (500,501,604,605,719,720,721,999,1000,16384,50000):check(n)
