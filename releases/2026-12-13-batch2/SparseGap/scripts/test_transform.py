"""Independent small-source optima, explicit witnesses, degree and cycle diagnostics."""
import itertools as it, functools
from transform import board, normalize_clique, normalize_planar

def maximum(n,E):
    adj=[0]*n
    for i,j in E:
        adj[i] |= 1 << j; adj[j] |= 1 << i
    @functools.cache
    def best(mask):
        if not mask: return 0
        v=(mask & -mask).bit_length()-1
        sub = mask ^ (1 << v)
        A=best(sub)
        B=best(sub & ~adj[v]) | (1 << v)
        return max(A,B,key=int.bit_count)
    ans=best((1<<n)-1)
    return {i for i in range(n) if (ans>>i)&1}

def check(B,A,cycles=False):
    n,m,k,R,t,N,M,L,H,U = [B[x] for x in ('n','m','k','R','t','core_order','core_size','path_length','cycle_length','order')]
    E=B['edges']
    assert len({tuple(sorted(p)) for p in E})==len(E)
    assert (N,M)==(n*(6*R*m+2)+t*(6*R+4), n*(6*R*m+1)+m+t*(6*R+5))
    assert U-N==3*N-2*M and len(E)==U-N+M
    G=[[] for _ in range(U)]
    for i,j in E:
        G[i].append(j); G[j].append(i)
    assert all(len(row)==(3 if i<N else 1) for i,row in enumerate(G))
    Q=[0]; color={0:0}
    for u in Q:
        for v in G[u]:
            if v not in color: color[v]=1-color[u];Q.append(v)
            assert color[v]!=color[u]
    assert len(Q)==U
    if cycles:
        for s in range(N):
            q=[s]; d={s:0}; p={s:-1}
            for v in q:
                for w in G[v]:
                    if w>=N: continue
                    if w not in d: d[w]=1+d[v];p[w]=v;q.append(w)
                    elif p[v]!=w and p[w]!=v: assert d[v]+d[w]+1>=6*R-2
    omit={v for v in range(n*L) if (v%L)%3!=(2 if v//L in A else 1)}
    omit.update(v for v in range(n*L,N) if (v-n*L)%H%3!=0)
    assert all(sum(w not in omit for w in G[v])>=2 for v in omit)
    assert len(omit)==n*(4*R*m+1)+t*(4*R+2)+len(A)
    cost=a=0
    for d in sorted(map(len,G)):
        if cost+d>len(E): break
        cost+=d; a+=1
    assert a==U-N+M//3
    if B['calibrated']: assert U-len(omit)+len(A)==a+1+k
    return U,len(E),a

def cases(n):
    edges=list(it.combinations(range(n),2))
    for mask in range(1<<len(edges)):
        yield [e for j,e in enumerate(edges) if mask>>j&1]

def test():
    cp=pp=0
    for n in range(1,5):
        cp_profiles=set(); pp_profiles=set()
        for E in cases(n):
            alpha=len(maximum(n,E))
            omega=len(maximum(n,[p for p in it.combinations(range(n),2) if p not in E]))
            for r in range(n+1):
                v,F,k=normalize_clique(n,E,r)
                A=maximum(v,F)
                assert len(A)==omega+n-r and k==n
                cp_profiles.add(check(board(v,F,k),A));cp+=1
                if n==1: continue
                try: v,F,k=normalize_planar(n,E,r)
                except ValueError: continue
                A=maximum(v,F)
                assert len(A)-k==alpha-r
                pp_profiles.add(check(board(v,F,k),A)); pp+=1
        assert len(cp_profiles)==1 and len(pp_profiles)==(n>1)
        print('order',n,'clique profile',next(iter(cp_profiles)),'planar profile',next(iter(pp_profiles),None))
    print('PASS clique reductions',cp,'planar-subcubic reductions',pp)
    count=0
    for n,E in [(1,[]),(2,[(0,1)]),(2,[(0,1),(0,1),(1,0)]),(3,[(0,1),(1,2),(2,0)])]:
        A=maximum(n,E)
        for R,t,root in it.product(range(1,5),[0,1,3],range(n)):
            check(board(n,E,0,R=R,t=t,root=root),A,True);count+=1
    print('PASS direct boards with BFS cycle checks',count)
    print('Verified actual feasible output witnesses + sorted annihilation costs, not all output subsets.')

if __name__=='__main__':test()
