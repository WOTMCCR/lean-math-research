"""Finite checks of non-Lean padding and planar component connection lemmas."""
from pathlib import Path
p=Path(__file__).with_name('board-audit.py')
s=p.read_text()
cut=s.index('for R in (1,2,4):')
exec(compile(s[:cut],p,'exec'),globals())

profiles={}
cnt=0
for n0 in range(1,4):
    A=list(combinations(range(n0),2))
    for q in range(1<<len(A)):
        E={uv for i,uv in enumerate(A) if q>>i&1}
        omega=alpha(n0,set(A)-E)
        for r in range(n0+1):
            padded=E|{(i,j) for j in range(n0,2*n0-r) for i in range(j)}
            cn=2*n0
            complement=set(combinations(range(cn),2))-padded
            joined=sorted(complement|{(v,cn) for v in range(cn)})
            n=cn+1
            assert source_conn(n,joined)
            al=alpha(n,joined)
            assert al==omega+n0-r
            m=n*(n-1)//2+2*n
            assert m>=len(joined)>0
            records=joined+[joined[-1]]*(m-len(joined))
            k=n0
            t=3*k+m+3-2*n
            assert t>0
            G,*_=board(n,records,1,t,0)
            F,l=complete(G)
            c=Counter(map(len,F))
            assert profiles.setdefault(n0,c)==c
            assert (al>=k)==(omega>=r) and (al==k)==(omega==r)
            cnt+=1
print('same padded profile across source relations and original thresholds',cnt)
for n,b in sorted(profiles.items()):print('order-only profile',n, sorted(b.items()))

def alpha_fast(n,E):
    G=[0]*n
    for u,v in E:G[u]|=1<<v;G[v]|=1<<u
    @lru_cache(None)
    def opt(S):
        if not S:return 0
        V=[x for x in range(n) if S>>x&1]
        u=max(V,key=lambda x:(S&G[x]).bit_count())
        if (G[u]&S)==0:return len(V)
        T=S ^ (1<<u)
        return max(opt(T),1+opt(T&~G[u]))
    return opt((1<<n)-1)

def connect(n,E):
    E={tuple(sorted(uv)) for uv in E}
    g=[set() for _ in range(n)]
    for a,b in E:g[a].add(b);g[b].add(a)
    rem=set(range(n));blocks=[]
    while rem:
        v=min(rem);rem.remove(v);block=[v]
        for x in block:
            todos=g[x]&rem;rem-=todos;block+=sorted(todos)
        blocks.append(block)
    old=n
    def root():
        nonlocal n
        n+=1;return n-1
    def join(a,b):
        assert a!=b
        pair=tuple(sorted((a,b)))
        assert pair not in E
        E.add(pair)
    def plug(x):
        a,b=root(),root();join(x,a);join(a,b);return a
    left=[];right=[];changes=0
    for j,bb in enumerate(blocks):
        x,y=bb[0],bb[0]
        if len(bb)>1:
            edge=tuple(sorted((x,min(g[x]))))
            E.remove(edge)
            path=[edge[0]]+[root() for _ in range(4)]+[edge[1]]
            x,y=path[2],path[3]
            for v,w in zip(path,path[1:]):join(v,w)
            changes+=2
        left.append(plug(x) if j else None)
        right.append(plug(y) if j+1<len(blocks) else None)
        changes+=int(j>0)+int(j+1<len(blocks))
    for a,b in zip(right,left[1:]):join(a,b)
    assert n>=old and source_conn(n,E)
    deg=Counter(x for uv in E for x in uv)
    assert all(v<=3 for v in deg.values())
    return n,sorted(E),changes

cases=[(2,[]),(5,[(0,1),(2,3)]),(5,[(0,1),(1,2),(2,0),(3,4)]),
       (6,[(0,1),(2,3),(3,4),(4,2)]),(5,[(0,1),(1,2),(1,3)])]
def chi(G,rot):
    # A rotation system defines an orientable cellular surface. For a
    # connected graph, Euler characteristic 2 certifies an embedding in S².
    for x,R in enumerate(rot):assert len(R)==len(set(R)) and set(R)==G[x]
    darts={(u,v) for u,S in enumerate(G) for v in S}
    faces=0;edges=len(darts)//2
    while darts:
        h=darts.pop();u,v=h
        while True:
            j=rot[v].index(u)
            u,v=v,rot[v][(j+1)%len(rot[v])]
            if (u,v)==h:break
            darts.remove((u,v))
        faces+=1
    return len(G)-edges+faces

def cyceq(a,b):
    return len(a)==len(b) and (not a or any(a[i:]+a[:i]==b for i in range(len(a))))
def planar_witness(n,E,R,t,root):
    G0=[set() for _ in range(n)]
    for a,b in E:iadd(G0,a,b)
    r0=[sorted(S) for S in G0]
    assert chi(G0,r0)==2
    G,P,C,X=board(n,E,R,t,root)
    dyn=[{} for _ in P]
    for (i,p),(j,q) in X:
        dyn[i][p]=j;dyn[j][q]=i
    r=[sorted(S) for S in G]
    for i,block in enumerate(P):
        order=[d for p,d in sorted(dyn[i].items())]
        forward=cyceq(order,r0[i])
        assert forward or cyceq(order[::-1],r0[i])
        for j,d in enumerate(block[1:-1],1):
            if len(G[d])==3:
                l,h=block[j-1],block[j+1]
                e,=G[d]-{l,h}
                r[d]=[l,e,h] if forward else [l,h,e]
    F,_=complete(G)
    r.extend([[] for _ in range(len(F)-len(G))])
    for d in range(len(G),len(F)):
        par,=F[d]
        r[par].append(d);r[d]=[par]
    assert bip_conn(F)
    return len(F),chi(F,r)

for n,E in cases:
    N,F,increment=connect(n,E)
    assert alpha_fast(N,F)==alpha_fast(n,E)+increment
    for R,t in ((1,0),(2,3)):
        vertices,euler=planar_witness(N,F,R,t,0)
        assert euler==2
        print('component joining',n,'->',N,'alpha increment',increment,
              'output vertices',vertices,'embedding Euler characteristic',euler)
print('PASS')
