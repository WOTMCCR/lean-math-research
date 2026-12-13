"""Independent adjacency construction, generic separator-based exact 2-domination,
greedy annihilation, and exhaustive small clique/hitting-set oracles.
No Lean, generated degree profiles, or worker scripts are used to compute g/a."""
from random import Random
from itertools import combinations
from collections import Counter,deque

def assignments(n):
    for i in range(1<<n):
        yield i
def subset(m,n):
    return [i for i in range(n) if m>>i & 1]
def mask(xs):
    return sum(1<<i for i in xs)
def pairs(n):
    return list(combinations(range(n),2))
def clq(n,E):
    return max(len(S) for S in map(lambda b:subset(b,n),assignments(n)) if all(x in E for x in combinations(S,2)))
def hitting(n,L):
    U=list(map(mask,L))
    return min(m.bit_count() for m in assignments(n) if all(m&e for e in U))
def encoder(n,E):
    pa,qa,pp,qp=range(n,n+4)
    out=[{pa,pp},{qa,qp}]
    for i in range(n):
        for j in range(n):
            if i!=j and tuple(sorted((i,j))) not in E:
                out.extend(({i,j},{pa,qa}))
            else:out.extend(({i,pa},{j,qa}))
    return out
def pad(n,E,r):
    assert 0<=r<=n
    return set(E)|{(i,j) for j in range(n,2*n-r) for i in range(j)}
def graph(n,sets,k):
    g=[]
    def v():
        g.append(set());return len(g)-1
    def e(i,j):
        assert i != j and j not in g[i]
        g[i].add(j);g[j].add(i)
    def leaves(x,num):
        for _ in range(num):e(x,v())
    z=v();leaves(z,2)
    X=[v() for _ in range(n+3*k)]
    for x in X:e(z,x);leaves(x,2)
    for L in sets:
        assert len(L)>=2
        y=v();leaves(y,1)
        for i in L:e(X[i],y)
    t=n+sum(map(len,sets))+3
    for _ in range(t):
        s=[v() for _ in range(4)]
        e(z,s[0])
        for i in range(4):e(s[i],s[(i+1)%4])
        for u in s[1:]:leaves(u,1)
    return g,z,X[:n]
def radius_bip(g,z):
    d={z:0};todo=deque([z])
    while todo:
        x=todo.popleft()
        for y in g[x]:
            if y not in d:d[y]=d[x]+1;todo.append(y)
            assert (d[x]+d[y])%2==1
    assert len(d)==len(g)
    return max(d.values())
def degenerate(g):
    remain=set(range(len(g)));deg=list(map(len,g))
    todo=deque(i for i in remain if deg[i]<=2)
    while todo:
        x=todo.popleft()
        if x not in remain:continue
        remain.remove(x)
        for y in g[x]&remain:
            deg[y]-=1
            if deg[y]==2:todo.append(y)
    return not remain
def ann(g):
    lim=sum(map(len,g))//2
    degrees=sorted(map(len,g));s=0
    for p,d in enumerate(degrees):
        s+=d
        if s>lim:return p
    return len(g)
def exact_two(g,boundary):
    forced=set(i for i,x in enumerate(g) if len(x)<2)
    assert forced.isdisjoint(boundary)
    # A boundary vertex may be omitted in every boundary assignment:
    # the oracle checks this independently using its exact forced neighbors.
    assert all(len(forced&g[x])>=2 for x in boundary)
    order={v:i for i,v in enumerate(boundary)}
    rem=set(range(len(g)))-forced-set(boundary)
    cost=[]
    while rem:
        o=rem.pop();c=[o]
        for x in c:
            add=rem&g[x]
            rem-=add;c+=sorted(add)
        pos={v:i for i,v in enumerate(c)}
        ports=sorted({v for x in c for v in g[x] if v in order})
        pi={v:i for i,v in enumerate(ports)}
        cs=[(mask(pos[v] for v in g[x] if v in pos),
             mask(pi[v] for v in g[x] if v in pi),
             len(g[x]&forced)) for x in c]
        tab=[]
        for b in assignments(len(ports)):
            best=min(q.bit_count() for q in assignments(len(c))
              if all(q>>j &1 or ((q&ii).bit_count()+(b&bb).bit_count()+ff>=2)
                     for j,(ii,bb,ff) in enumerate(cs)))
            tab.append(best)
        cost.append((tuple(order[v] for v in ports),tuple(tab)))
    groups=Counter(cost)
    best=min(b.bit_count()+sum(num*T[sum((b>>u&1)<<i for i,u in enumerate(I))] for (I,T),num in groups.items())
             for b in assignments(len(boundary)))
    return len(forced)+best

