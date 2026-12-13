"""Independent vertex/edge construction, exact local binary-state maximization,
shortest-cycle BFS and source alpha enumeration. No Lean formulas used to compute D."""
from collections import Counter,deque
from functools import lru_cache
from itertools import combinations,product
from random import Random
NEG=-10**6
BITS=tuple(product((0,1),repeat=2))
def alpha(n,E):
    G=[0]*n
    for u,v in E:G[u]|=1<<v;G[v]|=1<<u
    return max(x.bit_count() for x in range(1<<n) if all(not (x&G[u]) for u in range(n) if x>>u&1))
def iadd(g,a,b):
    assert a!=b and b not in g[a],('not simple',a,b)
    g[a].add(b);g[b].add(a)
def board(n,E,R,t,root):
    assert 0<=root<n and R>0 and all(a!=b for a,b in E)
    P=6*R*len(E)+2;Q=6*R+4
    rows=[list(range(i*P,(i+1)*P)) for i in range(n)]
    rings=[list(range(n*P+i*Q,n*P+(i+1)*Q)) for i in range(t)]
    g=[set() for _ in range(n*P+t*Q)]
    for block in rows+rings:
        for a,b in zip(block,block[1:]):iadd(g,a,b)
    for ring in rings:iadd(g,ring[-1],ring[0])
    native=[]
    ports=set()
    for j,(u,v) in enumerate(E):
        a,b=(u,6*R*j+4),(v,6*R*j+1)
        aa,bb=rows[u][a[1]],rows[v][b[1]]
        assert aa not in ports and bb not in ports and a!=b
        ports.update((aa,bb))
        iadd(g,aa,bb);native.append((a,b))
    for j,ring in enumerate(rings):
        a=rows[root][0] if j==0 else rings[j-1][0]
        b=ring[3]
        assert a not in ports and b not in ports
        ports.update((a,b));iadd(g,a,b)
    return g,rows,rings,native
def bind(block,pos,own,other,round):
    block.append((pos,own))
    if own and other:
        for j in (pos-1,pos+1):
            if round:block.append((j%round,0))
            elif j>=0:block.append((j,0))
@lru_cache(None)
def word(n,cyc,req):
    # This local optimizer does not use the paper's ceiling, a low word, or any
    # classification of maximizers. It explores all finite-state assignments.
    allow=[{0,1} for _ in range(n)]
    for i,a in req:
        if 0<=i<n:allow[i].intersection_update({a})
    score=NEG
    for a in allow[0]:
        for b in allow[1]:
            dp={(a,b):a+b}
            for A in allow[2:]:
                nxt={}
                for (x,y),val in dp.items():
                    for z in A:
                        if x+y+z<=2:nxt[y,z]=max(nxt.get((y,z),NEG),val+z)
                dp=nxt
            for (x,y),val in dp.items():
                if not cyc or (x+y+a<=2 and y+a+b<=2):score=max(score,val)
    return score
def exact_D(rows,rings,native,root):
    P=len(rows[0]);t=len(rings);Q=len(rings[0]) if t else 0
    @lru_cache(None)
    def chain(j,p,q):
        req0=[]
        bind(req0,3,q,p,Q)
        if j+1==t:return word(Q,True,tuple(sorted(req0)))
        best=NEG
        for a,b in BITS:
            req=req0.copy()
            bind(req,0,a,b,Q)
            w=word(Q,True,tuple(sorted(req)))
            s=chain(j+1,a,b)
            if w>=0 and s>=0:best=max(best,w+s)
        return best
    best=NEG
    for s in product(BITS,repeat=len(native)):
        requests=[[] for _ in rows]
        for ((i,p),(j,q)),(a,b) in zip(native,s):
            bind(requests[i],p,a,b,False);bind(requests[j],q,b,a,False)
        w=[word(P,False,tuple(sorted(req))) for req in requests]
        if not rings:
            if min(w)>=0:best=max(best,sum(w))
        elif all(a>=0 for i,a in enumerate(w) if i!=root):
            base=sum(a for i,a in enumerate(w) if i!=root)
            for a,b in BITS:
                r=requests[root].copy();bind(r,0,a,b,False)
                v=word(P,False,tuple(sorted(r)));z=chain(0,a,b)
                if v>=0 and z>=0:best=max(best,base+v+z)
    return best
def complete(g):
    out=[s.copy() for s in g]
    leaves=0
    for a,S in enumerate(g):
        assert len(S)<=3
        for _ in range(3-len(S)):
            b=len(out);out.append(set());iadd(out,a,b);leaves+=1
    return out,leaves
def bip_conn(g):
    parity={};comps=0
    for z in range(len(g)):
        if z in parity:continue
        comps+=1;parity[z]=0;q=deque([z])
        while q:
            x=q.popleft()
            for y in g[x]:
                if y not in parity:
                    parity[y]=parity[x]^1;q.append(y)
                assert parity[y]!=parity[x]
    return comps==1
def source_conn(n,E):
    g=[set() for _ in range(n)]
    for a,b in E:g[a].add(b);g[b].add(a)
    seen={0};q=[0]
    for x in q:
        for y in g[x]-seen:seen.add(y);q.append(y)
    return len(seen)==n
def girth(g):
    ans=10**8
    for root in range(len(g)):
        # Retain shortest path distances, counting edges not used as a BFS parent.
        dst={root:0};par={root:-1};q=deque([root])
        while q:
            x=q.popleft()
            if 2*dst[x]>=ans:continue
            for y in g[x]:
                if y not in dst:dst[y]=dst[x]+1;par[y]=x;q.append(y)
                elif par[x]!=y and par[y]!=x:ans=min(ans,dst[x]+dst[y]+1)
    return None if ans==10**8 else ans
def annihilation(g):
    m=sum(map(len,g))//2;x=0
    for i,d in enumerate(sorted(map(len,g))):
        x+=d
        if x>m:return i
    return len(g)
stat=Counter()
def check(n,E,R,t,root,k=None):
    G,P,C,X=board(n,E,R,t,root)
    A=alpha(n,E);D=exact_D(P,C,X,root)
    K=R*len(E);H=6*R+4;P0=6*K+2;N=len(G);M=sum(map(len,G))//2
    assert N==n*P0+t*H and M==n*(6*K+1)+len(E)+t*(H+1),('count',n,E,R,t)
    assert D==n*(4*K+1)+A+t*(4*R+2),('capacity',n,E,R,t,D)
    F,l=complete(G);m=sum(map(len,F))//2
    assert l==3*N-2*M and m==l+M
    assert set(map(len,F))=={1,3}
    assert bip_conn(F)==source_conn(n,E)
    q=girth(F);assert q is None or q>=6*R-2
    a=annihilation(F);g=len(F)-D
    assert a==l+M//3 and g==l+N-D
    if k is not None:
        assert 2*n+t==3*k+len(E)+3
        assert g+A==a+1+k and (g<=a+1)==(A>=k) and (g==a+1)==(A==k)
        stat['calibrated boards']+=1
    stat['independent exact boards']+=1
    stat['boards with repeated unordered records']+=len(set(tuple(sorted(p)) for p in E))<len(E)
    stat['acyclic final graphs']+=q is None
    stat['maximum output order']=max(stat['maximum output order'],len(F))
    return g,a,A,q,Counter(map(len,F))
for R in (1,2,4):
    for t in (0,1,3):
        check(1,[],R,t,0)
        check(2,[(0,1),(1,0)],R,t,1)
        check(3,[(0,1),(2,1),(1,0)],R,t,2)
        check(3,[(0,1)],R,t,2)  # deliberately disconnected source at root
rng=Random(0x904BB9F)
for _ in range(20):
    n=rng.randint(2,4);k=rng.randrange(n+1);m=rng.randrange(1,6)
    E=[tuple(rng.sample(range(n),2)) for i in range(m)]
    R=rng.randrange(1,4)
    t=3*k+m+3-2*n
    if t>=0:check(n,E,R,t,rng.randrange(n),k)
    else:assert alpha(n,E)>=k+1
hist=None
for E in (list(combinations(range(4),2)),[(0,1),(1,2),(2,3)]*2,[(0,1),(0,2),(0,3)]*2):
    n=4;k=2;R=2;t=3*k+len(E)+3-2*n
    g,a,A,q,h=check(n,E,R,t,2,k)
    print('same profile: alpha,g,a,girth,degree histogram',A,g,a,q,sorted(h.items()))
    if hist is None:hist=h
    else:assert hist==h
for n in range(1,6):
    P=list(combinations(range(n),2))
    for b in range(1<<len(P)):
        E=[x for j,x in enumerate(P) if b>>j&1]
        A=alpha(n,E)
        for k in range(n+1):
            if 3*k+len(E)+3-2*n<=0:
                assert A>=k+1
                stat['nonpositive-t cases checked']+=1
print('word optimizer cache',word.cache_info())
for a,v in sorted(stat.items()):print(a,v)
print('PASS')
