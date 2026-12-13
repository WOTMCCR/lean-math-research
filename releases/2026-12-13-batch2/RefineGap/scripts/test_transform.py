"""Independent encoder diagnostics. Exact synchronized color refinement to stability."""
from collections import Counter
from itertools import combinations
from transform import triangles, blocks, graph, transform

def test_family(cases):
    ref=None
    for H in cases:
        n=H["n"]
        A=[[] for _ in range(n)]
        for u,v in H["edges"]:
            A[u].append(v)
            A[v].append(u)
        assert all(len(set(t))==len(t) for t in A)
        f=[0]*n
        history=[]
        while True:
            key=[(f[u],tuple(sorted(f[v] for v in row))) for u,row in enumerate(A)]
            cnt=Counter(key)
            history.append(tuple(sorted(cnt.items())))
            rank={a:i for i,a in enumerate(sorted(cnt))}
            g=[rank[a] for a in key]
            if len(set(f))==len(rank):
                break
            f=g
        if ref is None: ref=history
        assert ref==history
    return len(ref)

def cases(n):
    e=list(combinations(range(n),2))
    for mask in range(1<<len(e)):
        yield [a for i,a in enumerate(e) if mask>>i&1]

def check():
    for n in range(2,5):
        instances=[]
        for E in cases(n):
            N,T=triangles(n,E)
            assert N==n+3*n*n and len(T)==n*n*(3*n+1)
            assert all(len(set(row))==2 for row in T)
            assert Counter(v for row in T for v in row)==Counter({v:2*n for v in range(N)})
            clique=max((set(A) for r in range(n+1) for A in combinations(range(n),r)
                        if all(p in E for p in combinations(A,2))),key=len)
            keep=set(range(N))-clique-set(range(n+1,N,3))
            assert len(keep)==n+2*n*n-len(clique)
            assert all(keep.intersection(row) for row in T)
            instances.append(graph(N,T,n+2*n*n-2))
        print('PASS fixed threshold',n,len(instances),'graphs, rounds to stability',test_family(instances))
    for n in range(1,4):
        print('PASS common order across thresholds',n,'rounds to stability',test_family(
            transform(dict(n=n,edges=E,threshold=r,pad=True)) for E in cases(n) for r in range(n+1)))
    for t in (0,1,2,3,8,16,32):
        k=7*t//2
        instances=[]
        for i in range(t+1):
            N,T=blocks(t,i)
            assert Counter(v for row in T for v in row)==Counter({v:2 for v in range(N)})
            U={6*j+v for j in range(t) for v in ((0,1,3,4) if j<i else (0,2,4))}
            assert len(U)==3*t+i and all(U.intersection(row) for row in T)
            H=graph(N,T,k)
            assert H['n']==156*t+9*k+24 and len(H['edges'])==180*t+9*k+26
            deg=Counter(v for e in H['edges'] for v in e)
            a=0; spare=len(H['edges'])
            for w in sorted(deg.values()):
                if w>spare: break
                a+=1; spare-=w
            assert a==108*t+7*k+16
            D={v for v,lab in enumerate(H['labels']) if deg[v]==1 or lab[0] in ('a','c') or
                 lab[0]=='x' and lab[1] in U}
            pay=Counter(v for e in H['edges'] for u,v in (e,e[::-1]) if u in D)
            assert all(pay[v]>=2 for v in set(range(H['n']))-D)
            assert len(D)==111*t+6*k+17+i
            instances.append(H)
        print('PASS t,k,order:',t,k,H['n'],'optimum witnesses',len(instances),
              'rounds to stability',test_family(instances))
    print('Finite tests verify the encoder and feasible witnesses, not optimality without Lean.')

if __name__=='__main__':check()
