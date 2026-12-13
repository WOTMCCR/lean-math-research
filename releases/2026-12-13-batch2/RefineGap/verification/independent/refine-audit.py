"""Independent actual graph constructions and exact component optimization, plus
bounded cross-graph message-refinement and rooted-tree homomorphism diagnostics."""
from pathlib import Path
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
p=Path(__file__).with_name('exact-graph-helpers.py')
exec(compile(p.read_text(),p,'exec'),globals())
stats=Counter()

@lru_cache(None)
def opt_piece(cs,n):
    out=[]
    for b in assignments(n):
        j=len(cs)
        # ascending size usually much faster than iterating all subsets
        for w in range(j+1):
            if any(all((q>>u)&1 or ((q&ii).bit_count()+(b&bb).bit_count()+ff>=2)
                       for u,(ii,bb,ff) in enumerate(cs))
                   for q in (mask(T) for T in combinations(range(j),w))):
                out.append(w);break
        else:raise AssertionError
    return tuple(out)

def g_exact(g,boundary):
    force={i for i,x in enumerate(g) if len(x)<2}
    assert not force.intersection(boundary)
    assert all(len(force&g[p])>=2 for p in boundary)
    idx={u:i for i,u in enumerate(boundary)}
    rem=set(range(len(g)))-force-set(boundary)
    tables=Counter()
    while rem:
        u=rem.pop();com=[u]
        for x in com:
            nxt=rem&g[x];rem-=nxt;com+=sorted(nxt)
        ports=sorted(set().union(*(g[x]&idx.keys() for x in com)))
        pi={x:i for i,x in enumerate(ports)};pos={x:i for i,x in enumerate(com)}
        cs=tuple((mask(pos[z] for z in g[x] if z in pos),
             mask(pi[z] for z in g[x] if z in pi),
             len(force&g[x])) for x in com)
        tables[tuple(idx[x] for x in ports),opt_piece(cs,len(ports))]+=1
    best=min(b.bit_count()+sum(m*T[sum(((b>>u)&1)<<q for q,u in enumerate(I))]
                          for (I,T),m in tables.items())
             for b in assignments(len(boundary)))
    return len(force)+best

def encode(n,E):
    records=[]
    for i,j in product(range(n),repeat=2):
        a=n+3*(n*i+j);b=a+1;c=a+2
        tri=({a,b},{a,c},{b,c})
        records.extend(tri*max(n-1,0))
        if i!=j and tuple(sorted((i,j))) not in E:
            records.extend(tri+({i,j},))
        else:
            records.extend(({i,a},{j,a},{b,c},{b,c}))
    return n+3*n*n,records

def exact_cover_enc(n,rows):
    ans=10**6
    for q in assignments(n):
        chosen=set(subset(q,n));base=len(chosen);used=[[] for _ in range(n*n)]
        for row in rows:
            if row&chosen:continue
            unhit={v for v in row if v>=n}
            if not unhit:break
            b=(min(unhit)-n)//3
            assert all((v-n)//3==b for v in unhit)
            used[b].append(mask((v-n)%3 for v in unhit))
        else:
            ans=min(ans,base+sum(min(z.bit_count() for z in range(8) if all(z&u for u in L)) for L in used))
    return ans

def qi(P,records,k,d,G):
    U=P+3*k;m=len(records);t=P+sum(map(len,records))+3
    c=[0,1,1]+[2]*P+[3]*(3*k)+[4]*(2*P)+[5]*(6*k)+[i for _ in range(m) for i in (6,7)]+[i for _ in range(t) for i in (8,9,10,9,11,12,11)]
    sz=[1,2,P,3*k,2*P,6*k,m,m,t,2*t,t,2*t,t]
    assert len(G)==len(c) and Counter(c)==Counter({i:b for i,b in enumerate(sz)})
    types=[{1:2,2:P,3:3*k,8:t},{0:1},{0:1,4:2,6:d},{0:1,5:2},{2:1},{3:1},
           {7:1,2:2},{6:1},{0:1,9:2},{8:1,10:1,11:1},{9:2,12:1},{9:1},{10:1}]
    filtered=lambda H:Counter({v:b for v,b in H.items() if b})
    for i,S in enumerate(G):
        assert Counter(c[j] for j in S)==filtered(types[c[i]])
    return tuple(sz),tuple(tuple(sorted(filtered(z).items())) for z in types)
def canonical(family,rounds=10):
    S=[[0]*len(G) for G in family]
    for i in range(rounds):
        h={}
        for j,G in enumerate(family):
            a=S[j]
            z=[(a[u],tuple(sorted(Counter(a[v] for v in nbr).items()))) for u,nbr in enumerate(G)]
            S[j]=[h.setdefault(x,len(h)) for x in z]
        one=Counter(S[0])
        assert all(Counter(a)==one for a in S)
    stats['joint canonical rounds']+=rounds
    return len(set(S[0]))
def alternative(family,rounds=9):
    st=[[17]*len(G) for G in family]
    for t in range(rounds):
        for j,G in enumerate(family):
            a=st[j]
            st[j]=[(a[u]*a[u]+sum((x+2)*z*z for x,z in Counter(a[v] for v in S).items())+t)%19
                   for u,S in enumerate(G)]
        assert all(Counter(a)==Counter(st[0]) for a in st)
    stats['arbitrary-state finite round updates']+=rounds
def hom(T,G):
    @lru_cache(None)
    def root(c):
        subs=list(map(root,c))
        a=[]
        for N in G:
            z=1
            for child in subs:
                z*=sum(child[j] for j in N)
            a.append(z)
        return tuple(a)
    return sum(root(T))
e=()
trees=[e,(e,),(e,e),(e,e,e),(e,(e,e)),((e,),((e,e),)),((e,e),(e,e,e)),((e,(e,)),(e,))]
def tree_eq(family):
    h=[hom(T,family[0]) for T in trees]
    assert all(h==[hom(T,g) for T in trees] for g in family[1:])
    stats['exact tree hom-count comparisons']+=len(trees)*(len(family)-1)

for n in range(4):
    P=pairs(n);cases=[{P[i] for i in subset(b,len(P))} for b in assignments(len(P))]
    for r in [0,n//2,n] if n>=2 else [0]:
        K=n+2*n*n-r; fam=[]; profile=None
        for E in cases:
            n1,R=encode(n,E); w=clq(n,E);tau=exact_cover_enc(n,R)
            assert all(len(row)==2 for row in R)
            f=Counter(v for row in R for v in row)
            assert f==Counter({v:2*n for v in range(n1)})
            G,h,X=graph(n1,R,K);fam.append(G)
            a=ann(G);g=g_exact(G,[h]+X[:n])
            assert radius_bip(G,h)<=4 and degenerate(G)
            sig=qi(n1,R,K,2*n,G)
            if profile is None:profile=sig
            else:assert profile==sig
            t=n1+2*len(R)+3;l=2*(n1+3*K)+len(R)+2+3*t
            assert g==l+2*t+tau and a+1==l+2*t+K
            if n>=2:
                assert n1==n+3*n*n and len(R)==n*n*(3*n+1)
                assert tau+w==n+2*n*n
                assert g+w==a+1+r and (g<=a+1)==(r<=w) and (g==a+1)==(r==w)
            stats['independent clique-encoding graph optima']+=1
        canonical(fam)
        alternative(fam)
        if n==3 and r==1:tree_eq(fam)

def six(t,i):
    R=[]
    for j in range(t):
        a=6*j
        if j<i:
            E=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]
        else:
            E=[(0,1),(1,0),(2,3),(3,2),(4,5),(5,4)]
        R.extend({a+u,a+v} for u,v in E)
    return R
for t,k in [(0,0),(0,2),(1,0),(2,7),(3,10),(4,0)]:
    Gs=[];C=None
    for i in range(t+1):
        P=6*t;R=six(t,i)
        f=Counter(v for Q in R for v in Q)
        assert f==Counter({v:2 for v in range(P)})
        G,h,X=graph(P,R,k);Gs.append(G)
        g=g_exact(G,[h]);a=ann(G)
        sig=qi(P,R,k,2,G)
        if C is None:C=sig
        else:assert C==sig
        assert radius_bip(G,h)<=4 and degenerate(G)
        assert (len(G),sum(map(len,G))//2)==(156*t+9*k+24,180*t+9*k+26)
        assert (a,g)==(108*t+7*k+16,111*t+6*k+17+i)
        print('interval',t,k,i,'n,m,a,g',len(G),sum(map(len,G))//2,a,g)
        stats['independent interval graph optima']+=1
    kclasses=canonical(Gs);alternative(Gs)
    print('possible nonempty cell labels / observed canonical colors',sum(x>0 for x in C[0]),kclasses)
    tree_eq(Gs)

for n in (1,2):
    E=list(pairs(n));fam=[];C=None
    for b0 in assignments(len(E)):
        B={E[j] for j in subset(b0,len(E))}
        for r in range(n+1):
            padded=pad(n,B,r)
            w=clq(2*n,padded)
            assert w==clq(n,B)+n-r
            P,R=encode(2*n,padded)
            k=2*n+2*(2*n)**2-n
            G,h,X=graph(P,R,k);fam.append(G)
            sig=qi(P,R,k,4*n,G)
            if C is None:C=sig
            else:assert C==sig
            stats['same-order padded profiles']+=1
    canonical(fam)
print('exact component optimization cache',opt_piece.cache_info())
for k,v in sorted(stats.items()):print(k,v)
print('PASS')
