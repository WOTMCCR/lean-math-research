"""Three indistinguishable connected graphs, different answers. Python 3.11+, NumPy.
Run: python3 -B triple_example.py. The solver uses the original graph only, not the reduction formula.
"""
from collections import Counter
from heapq import heappush,heappop
import numpy as np
from direct_domination import board

def optimum(graph):
    n=len(graph)
    assert n*(n+1)<2**31
    # One factor per vertex v, minimized over binary membership in the dominating set.
    # A violated constraint costs n+1, more than selecting every vertex. No rounding.
    factors={}
    bags=[set() for _ in graph]
    queue=[]
    def add(scope,array):
        k=len(factors)
        factors[k]=(scope,array)
        for v in scope:bags[v].add(k)
    def neighbors(v):
        return set().union(*(factors[k][0] for k in bags[v]))-{v}
    def refresh(v):
        heappush(queue,(len(neighbors(v)),v))
    for v,nbrs in enumerate(graph):
        scope=(v,*sorted(nbrs))
        x=np.indices((2,)*len(scope),dtype=np.int32)
        add(scope,np.where(x[0]+x.sum(0)>=2,x[0],n+1).astype(np.int32))
    for v in range(n):refresh(v)
    order=[]
    width=0
    while queue:
        deg,v=heappop(queue)
        if not bags[v]:continue
        rest=tuple(sorted(neighbors(v)))
        if deg!=len(rest):continue
        width=max(width,deg)
        assert width<=23
        scope=(v,*rest)
        costs=np.zeros((2,)*len(scope),dtype=np.int32)
        for k in sorted(bags[v]):
            row,tbl=factors[k]
            for w in row:bags[w].remove(k)
            indices=tuple(sorted(range(len(row)),key=lambda j:scope.index(row[j])))
            shape=tuple(2 if x in row else 1 for x in scope)
            costs+=tbl.transpose(indices).reshape(shape)
        order.append((v,rest,costs[1]<costs[0]))
        add(rest,np.minimum(costs[0],costs[1]))
        for w in rest:refresh(w)
    assert len(order)==n
    opt=sum(int(a) for s,a in factors.values() if not s)
    chosen=set()
    for v,rest,rule in reversed(order):
        if rule[tuple(int(w in chosen) for w in rest)]:chosen.add(v)
    assert len(chosen)==opt
    assert all(v in chosen or len(nbrs & chosen)>=2 for v,nbrs in enumerate(graph))
    return opt,width

def signature(g):
    cells=[('path',j,0,0) for _ in range(7) for j in range(38)]
    cells+=[('ring',j,h,0) for _ in range(7) for h in range(2) for j in range(10)]
    for v in range(406,len(g)):
        (parent,)=g[v]
        a,b,c,_=cells[parent]
        ordinal=sorted(w for w in g[parent] if w>=406).index(v)+1
        cells.append((a,b,c,ordinal))
    quotient={}
    assert Counter(map(len,g))=={1:350,3:406}
    assert len(g)==756 and sum(map(len,g))==1568
    assert set(Counter(cells).values())=={7}
    for v,nbrs in enumerate(g):
        row=sorted(cells[w] for w in nbrs)
        assert len(row)==len(set(row))
        assert quotient.setdefault(cells[v],row)==row
        for w in nbrs:
            assert (cells[v][1]+bool(cells[v][3])-cells[w][1]-bool(cells[w][3]))%2==1
    seen=set()
    queue=[0]
    while queue:
        v=queue.pop()
        if v not in seen:
            seen.add(v)
            queue.extend(g[v]-seen)
    assert len(seen)==756 and len(quotient)==108
    return quotient

if __name__=='__main__':
    print('NumPy',np.__version__)
    answers=[]
    for jumps in ((1,1,1),(1,2,2),(1,2,3)):
        layers=[[(i+k)%7 for i in range(7)] for k in jumps]
        graph=board(layers,1)
        quotient=signature(graph)
        if answers:assert quotient==prev
        prev=quotient
        g,width=optimum(graph)
        budget=sum(map(len,graph))//2
        a=0
        for cost in sorted(map(len,graph)):
            if cost>budget:break
            a+=1
            budget-=cost
        print(f'n=7 d=3 R=1 shifts={jumps} U=756 E=784 F=350 N=406 g={g} a={a} width={width} <=a+1:{g<=a+1} =a+1:{g==a+1}')
        answers.append((g,a))
    assert answers==[(494,494),(495,494),(496,494)]
    print('PASS: 108 equal fibers of size seven with the same quotient; both decision labels vary.')
