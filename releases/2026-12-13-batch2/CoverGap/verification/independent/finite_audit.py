"""Independent finite checks on reductions and lifted graphs. No claim of complexity formalization."""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations

def independent(n, edges):
    rows = [0]*n
    for a,b in edges:
        assert 0 <= a < n and 0 <= b < n and a != b
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    @lru_cache(None)
    def best(mask):
        if not mask:
            return ()
        v = (mask & -mask).bit_length()-1
        rest = mask ^ (1 << v)
        return max(best(rest), (v,) + best(rest & ~rows[v]), key=len)
    return set(best((1 << n)-1))

def lift(n, matchings):
    twin = [i^1 for i in range(2*n)]
    layers = [twin]
    for pairs in matchings:
        for delta in range(2):
            p = twin.copy()
            for a,b in pairs:
                for t in range(2):
                    x,y = 2*a+t,2*b+(t^delta)
                    p[x],p[y] = y,x
            layers.append(p)
    for p in layers:
        assert all(p[i] != i and p[p[i]] == i for i in range(2*n))
    return layers

def support(layers):
    return {tuple(sorted((x,y))) for p in layers for x,y in enumerate(p)}

def padding():
    count=0
    for n in range(1,5):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            E={e for j,e in enumerate(pairs) if mask>>j&1}
            w=len(independent(n,set(pairs)-E))
            for r in range(n+1):
                H=E|{(i,j) for i,j in combinations(range(2*n-r),2) if j>=n}
                Y=(set(combinations(range(2*n),2))-H)|{(i,3*n-1) for i in range(3*n-1)}
                X=lift(3*n, [[e] if e in Y else [] for e in combinations(range(3*n),2)])
                assert len(X)==1+3*n*(3*n-1)
                alpha=len(independent(6*n,support(X)))
                assert alpha==w+2*n-r-1
                assert (alpha>=2*n-1)==(w>=r) and (alpha==2*n-1)==(w==r)
                count+=1
    print("All labeled graph/target cases for orders 1..4:",count)

def check_board(layers,R):
    d,n=len(layers),len(layers[0])
    assert all(sorted(p)==list(range(n)) and all(p[i]!=i for i in range(n)) for p in layers)
    alpha_set=independent(n,support(layers))
    alpha=len(alpha_set)
    K=2*d*R
    L,H=6*K+2,6*R+4
    graph={}
    def link(a,b):
        assert a!=b and b not in graph.get(a,set())
        graph.setdefault(a,set()).add(b)
        graph.setdefault(b,set()).add(a)
    for i in range(n):
        for j in range(L-1):
            link((i,0,j,0),(i,0,j+1,0))
        for h in range(d-1):
            for j in range(H):
                link((i,h+1,j,0),(i,h+1,(j+1)%H,0))
            link((i,0,6*h,0),(i,h+1,3,0))
        for a,p in enumerate(layers):
            link((i,0,12*R*a+4,0),(p[i],0,6*R*(2*a+1)+1,0))
    t=n*(d-1)
    N,M=len(graph),sum(map(len,graph.values()))//2
    assert N==n*L+t*H and M==n*(L-1)+n*d+t*(H+1)
    for v in list(graph):
        assert len(graph[v])<=3
        for j in range(1,4-len(graph[v])):
            link(v,(*v[:-1],j))
    F=len(graph)-N
    assert F==3*N-2*M
    assert set(map(len,graph.values()))<={1,3}
    assert sum(map(len,graph.values()))==2*(F+M)
    seen=set()
    queue=[next(iter(graph))]
    while queue:
        v=queue.pop()
        if v not in seen:
            seen.add(v)
            queue.extend(graph[v]-seen)
    assert len(seen)==len(graph)
    color=lambda v:(v[2]+int(v[3]>0))%2
    assert all(color(v)!=color(w) for v,row in graph.items() for w in row)
    assert set(Counter(v[1:] for v in graph).values())=={n}
    quotient={}
    for v,row in graph.items():
        cells=sorted(w[1:] for w in row)
        assert len(cells)==len(set(cells))
        assert quotient.setdefault(v[1:],cells)==cells
    if R>1:
        for seed in graph:
            dist={seed:0}
            q=deque([(seed,None)])
            while q:
                v,parent=q.popleft()
                if 2*dist[v]>=6*R-2:
                    continue
                for w in graph[v]:
                    if parent==w:
                        continue
                    if w in dist:
                        assert dist[w]+dist[v]+1>=6*R-2
                    else:
                        dist[w]=dist[v]+1
                        q.append((w,v))
    budget=F+M
    annih=0
    for degree in sorted(map(len,graph.values())):
        if degree>budget:
            break
        budget-=degree
        annih+=1
    assert annih==F+M//3
    S={v for v in graph if not v[3] and v[2]%3!=(0 if v[1] else 2 if v[0] in alpha_set else 1)}
    assert len(S)==n*(4*K+1)+t*(4*R+2)+alpha
    assert all(len(graph[v]&S)<=1 and len(graph[v]-S)>=2 for v in S)
    gamma_witness=len(graph)-len(S)
    assert gamma_witness+alpha==annih+1+(n-3)//3
    print(f"n={n} d={d} R={R} U={len(graph)} E={F+M} alpha={alpha} a={annih} witness={gamma_witness} gap={gamma_witness-annih} cells={len(quotient)}")
    return quotient,gamma_witness-annih

def intervals(s):
    m=3*s
    common=None
    for i in range(m+1):
        rows=[[(a,a+1) for a in range(b,m-1,2)] for b in range(2)]
        rows += [[(a,m+3*a+j) for a in range(m)] for j in range(3)]
        rows += [[(m+3*a,m+3*a+1) for a in range(i)]]
        p=lift(4*m,rows)
        assert len(p)==13 and len(independent(8*m,support(p)))==9*s-i
        if s==1:
            table,gap=check_board(p,1)
            if common is None:common=table
            assert common==table and gap==i-s

def growth():
    total=0
    for n,d in [(6,7),(9,4),(24,13),(48,13),(120,13),(600,9901)]:
        for p,q in [(1,2),(2,3),(3,4),(3,11),(7,9)]:
            t=n*(d-1)
            A=4*(12*n*d+2*n+10*t)
            v=A**(q-p)
            lo,hi=0,v
            while hi-lo>1:
                m=(hi+lo)//2
                if m**p>=v:hi=m
                else:lo=m
            R=hi
            N=n*(12*R*d+2)+t*(6*R+4)
            M=n*(12*R*d+1)+n*d+t*(6*R+5)
            U=4*N-2*M
            assert (R-1)**p < v <= R**p and N<=U<=A*R and U**(q-p)<=R**q
            total+=1
    print("Integer-root/growth controls:",total)

if __name__=="__main__":
    padding()
    common=None
    for jumps in [[1,2,3,4],[1,2,3,3],[1,2,2,2],[1,1,1,1]]:
        table,gap=check_board([[(x+j)%9 for x in range(9)] for j in jumps],2)
        if common is None:common=table
        assert common==table
    check_board([[1,2,0]],2)
    for s in (1,2,3):
        intervals(s)
    growth()
    print("PASS. Witness sizes checked directly; optimality relies on the formal theorem.")
