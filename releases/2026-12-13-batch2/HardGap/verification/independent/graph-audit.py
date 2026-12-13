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

stat=Counter()
def check_hitting(n,sets,r):
    assert all(len(Q)>=2 for Q in sets)
    G,z,X=graph(n,sets,r)
    span=radius_bip(G,z)
    g=exact_two(G,[z]+X);a=ann(G)
    t=n+sum(map(len,sets))+3
    leaf=sum(len(x)==1 for x in G);m=sum(map(len,G))//2;N=n+3*r
    q=hitting(n,sets)
    assert len(G)==leaf+N+len(sets)+4*t+1
    assert m+3==leaf+3*(2*t+r)
    assert span==4
    assert g==leaf+2*t+q and a+1==leaf+2*t+r
    assert (g<=a+1)==(q<=r) and (g==a+1)==(q==r)
    assert not all(len(Q)==2 for Q in sets) or degenerate(G)
    stat['full independent graph optima']+=1
    return G,g,a,q
def check_clique(source_n,E,r):
    w=clq(source_n,E)
    L=encoder(source_n,E);k=source_n+2-r
    assert len(L)==2+2*source_n**2 and all(len(Q)==2 for Q in L)
    validate=Counter(i for Q in L for i in Q)
    expect={i:2*source_n for i in range(source_n)}
    expect.update({source_n:source_n**2+1,source_n+1:source_n**2+1,
                   source_n+2:1,source_n+3:1})
    assert validate==Counter(expect)
    G,g,a,tau=check_hitting(source_n+4,L,k)
    c=Counter(map(len,G))
    assert tau+w==source_n+2 and g+w==a+1+r
    assert (g<=a+1)==(r<=w) and (g==a+1)==(r==w)
    stat['clique reductions']+=1
    return c,g,a,w

for n in range(4):
    P=pairs(n); prof={}
    for b in assignments(len(P)):
        E={P[i] for i in subset(b,len(P))}
        for r in range(n+1):
            c,g,a,w=check_clique(n,E,r)
            assert prof.setdefault(r,c)==c
            if n==3 and r==2 and b in (0,3,7):print('same n=3,r=2',sorted(E),'w,g,a',w,g,a,'degree multiset',sorted(c.items()))
    by_n={}
    for b in assignments(len(P)):
        E={P[x] for x in subset(b,len(P))}
        for r in range(n+1):
            Q=pad(n,E,r)
            assert clq(2*n,Q)==clq(n,E)+n-r
            c,g,a,w=check_clique(2*n,Q,n)
            # This key crosses different source adjacencies and thresholds.
            assert by_n.setdefault(n,c)==c
            assert sum(c.values())==128*n*n+29*n+114
            assert (g<=a+1)==(r<=clq(n,E)) and (g==a+1)==(r==clq(n,E))
            stat['order-only padded profiles']+=1

rnd=Random(0x64bf7aa8)
for n in range(5):
    all_sets=[set(S) for i in range(2,n+1) for S in combinations(range(n),i)]
    instances=[[]]
    if all_sets:
        instances.append([set(range(n))]*3)
        for _ in range(4):
            instances.append([rnd.choice(all_sets) for _ in range(rnd.randrange(7))])
    for sets in instances:
        for r in range(n+2):check_hitting(n,sets,r)
        if n>=3 and sets==[set(range(n))]*3:
            G,z,X=graph(n,sets,0)
            assert not degenerate(G)
            stat['rank>=3 genuinely not 2-degenerate']+=1
# Edge-case decisions with out-of-range binary integers do not instantiate a huge graph.
huge=(1<<256)+9
def threshold_clique(n,E,r,exact):
    if r>n:return False
    return (clq(n,E)==r) if exact else (clq(n,E)>=r)
assert all(not threshold_clique(3,set(),huge,exact) for exact in [False,True])
print('binary threshold outside [0,n] checked separately; no giant graph instantiated')
for k,v in sorted(stat.items()):print(k,v)
print('PASS')
