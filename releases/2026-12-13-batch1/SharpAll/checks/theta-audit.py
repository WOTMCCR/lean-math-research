"""Deterministic, ordinary-Python tests for the proposed noncactus equality theorem.
No graph library, no system calls, no network. Diagnostics only, not proof."""
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
from collections import Counter
import random
rng=random.Random(293827)
counts=Counter()
def theta(lengths):
    s=2;paths=[];edges=set()
    for d in lengths:
        p=[0,*range(s,s+d-1),1];s+=d-1
        paths.append(p)
        for x,y in zip(p,p[1:]):edges.add(tuple(sorted((x,y))))
    assert len(edges)==s+1==sum(lengths)
    return s,edges,paths
def parameters(n,E):
    N=[0]*n
    for x,y in E:N[x]|=1<<y;N[y]|=1<<x
    d=[v.bit_count() for v in N]
    assert min(d)>0
    a=0;s=0
    for q in sorted(d):
        s+=q
        if s>len(E):break
        a+=1
    order=sorted(range(n),key=lambda i:(d[i],-i))
    @lru_cache(None)
    def cover(T):
        if not T:return 0
        x=next(i for i in order if T>>i&1)
        opts=N[x];best=n
        while opts:
            ybit=opts&-opts
            y=ybit.bit_length()-1
            opts^=ybit
            best=min(best,1+cover(T&~N[y]))
        return best
    g=cover((1<<n)-1)
    return a,g
def branch_seed(n,E,paths):
    colors={};N=[set() for _ in range(n)]
    for x,y in E:N[x].add(y);N[y].add(x)
    for p in paths:
        for i,x in enumerate(p):
            b=i%4<2
            if x in colors:assert colors[x]==b
            colors[x]=b
    for t in range(n):
        c=colors.copy()
        if t>1:
            p=next(p for p in paths if t in p)
            i=p.index(t)
            for k in range(i+1,len(p)-1,2) if i%2 else range(1,i,2):
                x=p[k];c[x]=not c[x]
        A={u for u in c if c[u]};B=set(c)-A
        defects=[v for v in range(n) if not (A&N[v] and B&N[v])]
        assert t in defects and len(defects)==2,(paths,t,defects)
        u=next(v for v in defects if v!=t)
        (A if not (A&N[u]) else B).add(min(N[u]))
        assert sum(map(len,(A,B)))==n+1 and A|B==set(range(n))
        assert all(A&N[v] and B&N[v] for v in range(n) if v!=t)
        assert A&N[t] or B&N[t]
        counts['branch_seeds']+=1
def arm_test():
    for m in [1,5,9,13,17]:
        for b in range(1<<(m+1)):
            counts['arm_words']+=1
            if any(not (b>>(i-1)&5) for i in range(1,m)):continue
            f=lambda i:b>>i&1
            k=m//4
            assert sum(map(f,range(2,m,2)))>=k+max(0,f(m-1)-f(0))
            assert sum(map(f,range(1,m,2)))>=k+max(0,f(1)-f(m))
            counts['admissible_arm_words']+=1
arm_test()
for ls in combinations_with_replacement(range(1,15),3):
    if ls[1]<2:continue
    n,E,paths=theta(ls);a,g=parameters(n,E)
    assert (g==a+1)==all(x%4==1 for x in ls),(ls,a,g)
    counts['pure_theta']+=1
    if g==a+1:counts['sharp_theta']+=1
    if ls[0]%4==ls[1]%4==ls[2]%4 and ls[0]%2:
        branch_seed(n,E,paths)
        assert g==n//2+(ls[0]%4==1)
        for t in range(n):
            a1,g1=parameters(n+1,E|{(t,n)})
            assert g1<=a1
            counts['single_leaf']+=1
        for x,y in combinations(range(n),2):
            if (x,y) not in E:
                a1,g1=parameters(n,E|{(x,y)})
                assert g1<=a1
                counts['single_chord']+=1
        for _ in range(24):
            size=n+rng.randint(1,7)
            F=E.copy()
            for b in range(n,size):F.add((rng.randrange(b),b))
            for j in range(rng.randrange(5)):F.add(tuple(sorted(rng.sample(range(size),2))))
            a1,g1=parameters(size,F)
            assert g1<=a1
            counts['extensions']+=1
for k in sorted(counts):print(k,counts[k])
