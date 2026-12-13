"""Independent finite regression: integer min-plus elimination on the original domination constraints.
No input optimum, special vertex classes, graph invariant identity, scipy or external solver is used to solve.
Run: python3 -B direct_domination.py. No general proof is inferred from bounded tests.
"""
from collections import Counter
from heapq import heapify, heappush, heappop
from itertools import combinations, permutations, product
from math import inf

def board(perms,r):
    n,d=len(perms[0]),len(perms)
    l,h=12*d*r+2,6*r+4
    graph=[]
    def block(k):
        start=len(graph)
        graph.extend(set() for _ in range(k))
        return start
    def edge(a,b):
        assert a!=b and b not in graph[a]
        graph[a].add(b)
        graph[b].add(a)
    paths=[block(l) for i in range(n)]
    for a in paths:
        for i in range(l-1):
            edge(a+i,a+i+1)
        for j in range(d-1):
            b=block(h)
            for i in range(h):
                edge(b+i,b+(i+1)%h)
            edge(a+6*j,b+3)
    for j,p in enumerate(perms):
        for i,y in enumerate(p):
            edge(paths[i]+12*r*j+4,paths[y]+12*r*j+6*r+1)
    for v in range(len(graph)):
        while len(graph[v])<3:
            edge(v,block(1))
    return graph

def solve(graph):
    bags=[set() for v in graph]
    queue=[(0,v) for v in range(len(graph))]
    heapify(queue)
    factors={}
    def add(row,table):
        key=len(factors)
        factors[key]=(row,table)
        for v in row:
            bags[v].add(key)
    def near(v):
        return set().union(*(factors[k][0] for k in bags[v]))-{v}
    def refresh(v):
        heappush(queue,(len(near(v)),v))
    for v,nbrs in enumerate(graph):
        row=(v,*sorted(nbrs))
        table=[]
        for bits in range(1<<len(row)):
            own=bits&1
            received=(bits>>1).bit_count()
            table.append(own if 2*own+received>=2 else inf)
        add(row,table)
    for v in range(len(graph)):
        refresh(v)
    width=0
    history=[]
    while queue:
        degree,v=heappop(queue)
        if not bags[v]:
            continue
        rest=tuple(sorted(near(v)))
        if len(rest)!=degree:
            continue
        width=max(width,degree)
        assert degree<=14
        order=(v,*rest)
        group=[]
        for k in sorted(bags[v]):
            row,tbl=factors[k]
            for w in row:
                bags[w].remove(k)
            group.append((tuple(order.index(u) for u in row),tbl))
        def cost(bits):
            total=0
            for places,tbl in group:
                idx=0
                for j,k in enumerate(places):
                    idx|=((bits>>k)&1)<<j
                total+=tbl[idx]
            return total
        mins=[]
        best=[]
        for bits in range(1<<degree):
            a=cost(2*bits)
            b=cost(2*bits+1)
            mins.append(min(a,b))
            best.append(int(b<a))
        history.append((v,rest,best))
        add(rest,mins)
        for w in rest:
            refresh(w)
    assert len(history)==len(graph)
    opt=sum(t[0] for row,t in factors.values() if not row)
    chosen=set()
    for v,rest,best in reversed(history):
        bits=sum(1<<i for i,w in enumerate(rest) if w in chosen)
        if best[bits]:chosen.add(v)
    assert len(chosen)==opt
    assert all(v in chosen or len(nbrs & chosen)>=2 for v,nbrs in enumerate(graph))
    return opt,width

def test(perms,r):
    graph=board(perms,r)
    g,width=solve(graph)
    n=len(perms[0])
    alpha=max(len(s) for k in range(n+1) for s in combinations(range(n),k)
              if all(p[i] not in s for p in perms for i in s))
    budget=sum(map(len,graph))//2
    a=0
    for cost in sorted(map(len,graph)):
        if cost>budget:break
        a+=1
        budget-=cost
    assert g-a==(n+2)//3-alpha
    if n%3==0:
        assert (g<=a+1)==(alpha>=n//3-1)
        assert (g==a+1)==(alpha==n//3-1)
    return g,a,width

if __name__=='__main__':
    total=0
    for d,bound in [(1,5),(2,4)]:
        for n in range(2,bound+1):
            pp=[p for p in permutations(range(n)) if all(v!=u for v,u in enumerate(p))]
            c=Counter(test(t,1) for t in product(pp,repeat=d))
            total+=sum(c.values())
            print(f'n={n} d={d} R=1: {sum(c.values())} inputs. (g, a, elimination width): multiplicity',dict(sorted(c.items())))
    assert total==142
    print('PASS:',total,'ordered fixed-point-free inputs, including repeated layers and disconnected sources.')
