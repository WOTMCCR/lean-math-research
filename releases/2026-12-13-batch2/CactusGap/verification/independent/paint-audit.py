#!/usr/bin/env python3
"""Independent atlas/checker for cactus reduction scores. Does not import Lean or generated palette data."""
from itertools import product
from functools import lru_cache
from random import Random
from collections import Counter
from pathlib import Path
import gzip,sys
stats=Counter()
rng=Random(17031707)
P=(3,2,1,0) # lock, two, one, free
lamp=lambda s:int(s==0)
B=list(product(range(3),repeat=2))
def elem(x):
    while x:
        y=x&-x
        yield y.bit_length()-1
        x^=y
def masks(s):
    x=s
    while True:
        yield x
        if not x:return
        x=(x-1)&s
def mk(n,e):
    A=[0]*n
    for x,y in e:
        assert x!=y and not (A[x]&(1<<y))
        A[x]|=1<<y
        A[y]|=1<<x
    return tuple(A)
def conn(A,s):
    if not s:return False
    seen=s&-s;q=seen
    while q:
        y=q&-q;q-=y;v=y.bit_length()-1
        got=A[v]&s&~seen;q|=got;seen|=got
    return seen==s
def rings_small(A):
    ls=[]
    charged=set()
    n=len(A)
    def rec(p,M,d):
        x=p[-1]
        for y in elem(A[x]):
            if y<p[0]:continue
            if y==p[0]:
                if len(p)>=3 and p[1]<x:
                    es={tuple(sorted((p[i-1],p[i]))) for i in range(len(p))}
                    if charged&es:
                        raise ValueError
                    charged.update(es)
                    ls.append((tuple(p),M))
                continue
            if M&(1<<y):continue
            rec(p+[y],M|(1<<y),d+1)
    for v in range(n):rec([v],1<<v,1)
    assert len({m for _,m in ls})==len(ls)
    return ls

def rings(A):
    # Independent linear time edge-biconnected decomposition.
    # A non-bridge block of an edge cactus has a degree-two ring.
    n=len(A); clock=0; stack=[]; t=[-1]*n; lo=[-1]*n; ls=[]
    def add_block(x,y):
        es=[]
        while True:
            a,b=stack.pop();es.append((a,b))
            if (a,b)==(x,y):break
        if len(es)==1:return
        B={}
        for a,b in es:
            B.setdefault(a,[]).append(b)
            B.setdefault(b,[]).append(a)
        if not all(len(row)==2 for row in B.values()):raise ValueError
        a=min(B);v=min(B[a]);c=[a]
        while v!=a:
            w,=set(B[v])-{c[-1]}
            c.append(v);v=w
        assert len(c)==len(B)>=3
        ls.append((tuple(c),sum(1<<i for i in c)))
    def dfs(x,pr):
        nonlocal clock
        t[x]=lo[x]=clock;clock+=1
        for y in elem(A[x]):
            if y==pr:continue
            if t[y]<0:
                stack.append((x,y));dfs(y,x);lo[x]=min(lo[x],lo[y])
                if lo[y]>=t[x]:add_block(x,y)
            elif t[y]<t[x]:
                stack.append((x,y));lo[x]=min(lo[x],t[y])
    dfs(0,-1)
    assert not stack and all(v>=0 for v in t)
    if n<=7:assert sorted(ls)==sorted(rings_small(A))
    return ls
def qopt(A):
    d=tuple(map(int.bit_count,A))
    return max(p.bit_count() for p in masks(sum(1<<i for i,x in enumerate(d) if x>=2))
        if all((A[i]&p).bit_count()+2<=d[i] for i in elem(p)))
def ann(A):
    d=sorted(map(int.bit_count,A));m=sum(d)//2;t=0;a=0
    for v in d:
        if t+v>m:break
        t+=v;a+=1
    return a
def calc_info(p):
    x=tuple(int(i!=2 and j!=2 and p[0]!=0 and P[p[0]]<=lamp(i)+lamp(j)) for i,j in B)
    for a in p[1:]:
        _x=[]
        for i,j in B:
            keep=x[3*i]
            if j!=2 and a!=0 and P[a]<=1+lamp(j):
                h=1 if P[a]<=lamp(j) else 2
                keep=max(keep,1+x[3*i+h])
            _x.append(keep)
        x=tuple(_x)
    q=x[0]
    if x[4]<q:s='force'
    elif x[8]==q:s='pair'
    elif x[5]==q or x[7]==q:s='one'
    else:s='zero'
    h=all(a==2 for a in p) and len(p)%3==0
    return q,s,int(h)
def k_apply(s,a):
    return 0 if s=='force' or a==0 else P.index(max(0,P[a]-{'pair':2,'one':1,'zero':0}[s]))
def charge(d,t,a):
    return (1,min(t,d),min(t+1,d),d)[a]
def moves(A,cyc,S,k,caps,reverse_paths=False):
    outs=[]
    for x in elem(S):
        active=A[x]&S
        if active.bit_count()!=1:continue
        y=active.bit_length()-1
        t=(A[y]&S).bit_count()-1
        a,b=k[x],k[y]
        p=int(a>=2);sg=('one','one','force','zero')[a]
        B=k_apply(sg,b)
        N=list(k);N[y]=B;N[x]=1
        L=tuple(1+d*p+charge(d,t,B)-charge(d,1,a)-charge(d,t+1,b) for d in caps)
        assert all(v>=0 for v in L)
        outs.append((S^(1<<x),tuple(N),0,L,p,('leaf',x,y)))
    for cy,C in cyc:
        if C&S!=C:continue
        attach=[v for v in cy if A[v]&S&~C]
        if len(attach)>1:continue
        for y in attach or cy:
            i=cy.index(y)
            path=cy[i+1:]+cy[:i]
            assert all((A[x]&S).bit_count()==2 for x in path)
            w=tuple(k[v] for v in path)
            p,sg,z=calc_info(w)
            assert (p,sg,z)==calc_info(w[::-1])
            if z:
                assert len(cy)%3==1 and sum((A[v]).bit_count()==2 for v in cy)<=1
            t=(A[y]&S).bit_count()-2
            B=k_apply(sg,k[y])
            L=tuple(len(cy)+d*p+int(d==3)*z+charge(d,t,B)
                -charge(d,t+2,k[y])-sum(charge(d,2,k[x]) for x in path) for d in caps)
            assert all(v>=0 for v in L)
            N=list(k);N[y]=B
            for x in path:N[x]=1
            outs.append((S^ (C^(1<<y)),tuple(N),z,L,p,('ring',cy,y)))
    assert outs
    return outs
def check(A,cy,results,g,caps):
    n=len(A); deg=tuple(map(int.bit_count,A));m=sum(deg)//2;a=ann(A);q=n-g
    rare=sum(len(C)%3==1 and sum(deg[v]==2 for v in C)<=1 for C,_ in cy)
    assert g<=a+1+rare//3
    global_net=set()
    for z,L,p in results:
        assert z<=rare and p==q
        assert all(sum(min(t,d) for t in deg)+l==m+d*q+1+int(d==3)*z for d,l in zip(caps,L))
        Z=z-L[caps.index(3)]
        global_net.add((Z,tuple(l for d,l in zip(caps,L) if d!=3)))
        assert (g<=a+1)==(Z<=2)
        assert (g==a+1)==(Z<=2 and (Z>=0 or any(d<=n and d!=3 and l==0 for d,l in zip(caps,L))))
        for s in range(g+1):
            assert (g>a+s)==(Z>=3*s or (s==0 and any(d<=n and d!=3 and l==0 for d,l in zip(caps,L))))
        if Z>=3:assert g==a+1+Z//3
        stats['distinct_terminal_score_examples']+=1
    assert len(global_net)==1
    return rare
def exhaustive(A,cyc):
    n=len(A);S=(1<<n)-1;caps=tuple(range(2,n+5))
    outside=[0]
    @lru_cache(None)
    def seq(s,k):
        assert conn(A,s)
        for v in elem(s):
            if k[v]!=1:
                assert A[v]&~s  # some original neighbor off active graph
        if s.bit_count()==1:
            Ink=k[s.bit_length()-1]; last=int(Ink in (1,3))
            return frozenset({(0,(last,)*len(caps),int(Ink==3))}),1
        outcomes=set();count=0
        for ss,kk,b,L,p,_ in moves(A,cyc,s,k,caps):
            rr,ways=seq(ss,kk);count+=ways
            for z,M,q in rr:outcomes.add((z+b,tuple(x+y for x,y in zip(L,M)),p+q))
        return frozenset(outcomes),count
    results,count=seq(S,(1,)*n)
    # Count structural choices, with orientations checked equal at each ring.
    stats['complete_reduction_schedules']+=count
    stats['memoized_graph_ink_states']+=seq.cache_info().currsize
    stats['graphs_with_variable_hot_count']+=len({z for z,_,_ in results})>1
    g=n-qopt(A);r=check(A,cyc,results,g,caps)
    return results,(n,sum(map(int.bit_count,A))//2,g,ann(A),r)
def sample(A,cy,expected,polls=12):
    n=len(A);caps=tuple(range(2,n+5))
    results=set()
    for _ in range(polls):
        s=(1<<n)-1;k=(1,)*n;z=0;L=(0,)*len(caps);p=0
        while s.bit_count()>1:
            assert conn(A,s)
            s,k,b,M,q,_=rng.choice(moves(A,cy,s,k,caps))
            z+=b;L=tuple(a+d for a,d in zip(L,M));p+=q
        I=k[s.bit_length()-1];z+=0;p+=int(I==3);L=tuple(d+int(I in (1,3)) for d in L)
        results.add((z,L,p))
        stats['sampled_complete_schedules']+=1
    return check(A,cy,results,expected,caps)
def chain(c):
    if c==0:return mk(2,[(0,1)])
    E=[];p=0
    for i in range(c):
        a,b,d,e,h,j=range(6*i+1,6*i+7)
        E.extend([(p,a),(a,b),(b,d),(d,e),(e,a),(b,h),(e,j)])
        p=d
    E.append((p,6*c+1))
    return mk(6*c+2,E)
def all_tests():
    f=Path(sys.argv[1])
    for entry in gzip.decompress(f.read_bytes()).decode().split('GRAPH ')[1:]:
        name,h,*body=entry.splitlines();n=int(h.split()[1])
        if n<2:continue
        A=mk(n,(tuple(map(int,row.split())) for row in body if row))
        if not conn(A,(1<<n)-1):continue
        stats['connected_atlas_graphs_filtered']+=1
        try:C=rings(A)
        except ValueError:
            try:rings_small(A)
            except ValueError:continue
            raise AssertionError(('decompositions_disagree',A))
        exhaustive(A,C)
        stats['connected_atlas_cacti']+=1
    for label in ('complete_reduction_schedules','memoized_graph_ink_states',
                  'distinct_terminal_score_examples','graphs_with_variable_hot_count'):
        print('atlas_'+label,stats[label])
    # Explicit proof that the hot counter is not invariant.
    A=mk(7,[(0,1),(1,2),(2,3),(3,0),(1,4),(2,5),(3,6)])
    out,nt=exhaustive(A,rings(A))
    vals={(z,L[0],L[1],L[2],p) for z,L,p in out}
    assert nt==(7,7,5,4,1) and vals=={(0,1,0,2,2),(1,1,1,2,2)}
    print('hot count is genuinely schedule-dependent',nt,sorted(vals),'tuple order z,L2,L3,L4,q')
    for c in range(21):
        A=chain(c); g=4*c+2
        assert ann(A)==(11*c+5)//3
        if c<=3:assert len(A)-qopt(A)==g
        cyc=rings(A)
        assert len(cyc)==c
        assert sample(A,cyc,g,8)==c and g-ann(A)==1+c//3
        if c in (0,1,2,3,4,5,6,20):print('sharp chain c,n,m,g,a',c,len(A),sum(map(int.bit_count,A))//2,g,ann(A))
    for k in (3,4,5,6,7,8,9,10,11):
        A=mk(k,[(v,(v+1)%k) for v in range(k)])
        r=sample(A,rings(A),k-qopt(A))
        assert r==0  # a bare cycle never fulfills the original degree condition
    # Two cycles sharing one cut vertex are allowed, but overlap on an edge is not.
    A=mk(10,[(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6),(6,0),(1,7),(4,8),(5,9)])
    r=sample(A,rings(A),len(A)-qopt(A),30)
    print('two squares sharing one root, exact gamma/ann/rare',len(A)-qopt(A),ann(A),r)
    for k,v in sorted(stats.items()):print(k,v)
    print('PASS')
all_tests()
