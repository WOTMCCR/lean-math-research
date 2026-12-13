#!/usr/bin/env python3
# Stdlib only; pass atlas.dat.gz explicitly.
from itertools import combinations, combinations_with_replacement,product
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys,gzip
C=Counter()
def graph(n, edges):
    A=[0]*n
    for x,y in edges:
        assert 0<=x<n and 0<=y<n and x!=y and not (A[x]&(1<<y))
        A[x]|=1<<y;A[y]|=1<<x
    return tuple(A)
def elems(s):
    while s:
        x=s&-s;yield x.bit_length()-1;s-=x
def masks(s):
    z=s
    while True:
        yield z
        if not z:return
        z=(z-1)&s
def components(A,s):
    while s:
        seen=s&-s;q=seen
        while q:
            v=q&-q;q-=v
            r=A[v.bit_length()-1]&s&~seen;seen|=r;q|=r
        yield seen;s^=seen
def pack(A,k):
    n=len(A);eligible=sum(1<<x for x in range(n) if k[x]>=2)
    best=-1;opts=[]
    for u in masks(eligible):
        p=u.bit_count()
        if p>=best and all((A[x]&u).bit_count()+2<=k[x] for x in elems(u)):
            if p>best:best=p;opts=[]
            opts.append(u)
    return best,opts
def counts(A):
    deg=tuple(map(int.bit_count,A))
    return len(A),sum(deg)//2,deg
def ann(A):
    _,m,D=counts(A);a=s=0
    for i in sorted(D):
        if s+i>m:break
        a+=1;s+=i
    return a
def edges(A):
    return [(i,j) for i,a in enumerate(A) for j in elems(a) if i<j]
def fmax(n):
    return (n+16)//18-int(n>=21 and n%18==3)
def permitted(n,r):
    return n>=18*r+2 and (r==0 or n!=18*r+3)
def bump(n,r):
    return int((r==0 and n==3) or (r>=1 and n==18*r+4))
def expected_rank(n,r):
    return 3*r+bump(n,r)
def atlas(file):
    for entry in gzip.decompress(file.read_bytes()).decode().split('GRAPH ')[1:]:
        _,hdr,*body=entry.splitlines()
        n=int(hdr.split()[1])
        if n:yield graph(n,(tuple(map(int,row.split())) for row in body if row))
def squares(A,k):
    if any(q==2 or q>=4 for q in k):return False
    n,m,_=counts(A);high=sum(1<<v for v,q in enumerate(k) if q==3)
    if 4*(m+1-n)!=high.bit_count():return False
    opts=[]
    for b in combinations(elems(high),4):
        s=sum(1<<v for v in b)
        if all((A[v]&s).bit_count()==2 for v in b):opts.append(s)
    @lru_cache(None)
    def cover(s):
        return not s or any(cover(s^u) for u in opts if (s&-s)&u and (u&s)==u)
    return cover(high)
def robust(A,k,opts):
    n=len(A)
    for b in range(4):
        for J in combinations_with_replacement(range(n),b):
            t=Counter(J)
            assert any(sum(t[v] for v in elems(U))<=max(0,b-2) and
             all((A[v]&U).bit_count()+2+t[v]<=k[v] for v in elems(U)) for U in opts),(A,k,J)
            C['external_demand_multisets']+=1
def w(k):
    return 4 if k<=1 else 9 if k==2 else 14
def check_marked(A,k,full=True):
    n,m,D=counts(A);p,opts=pack(A,k)
    F=sum(w(q) for q in k)-4*m-18*p
    pattern=squares(A,k)
    assert F<=4 and (F>=3)==pattern,(A,k,F,pattern)
    if pattern:
        assert F==4 and p==2*(m+1-n)
        C['rigid_cases']+=1
        if full:robust(A,k,opts)
    C['marked_label_instances']+=1
def ordinary(A):
    return len(A)-pack(A,counts(A)[2])[0]
def small():
    maxima={}; bestranks={}
    for A in atlas(Path(sys.argv[1])):
        n,m,D=counts(A)
        if len(tuple(components(A,(1<<n)-1)))!=1:continue
        if n>=2:
            g,a=ordinary(A),ann(A);c=m+1-n
            assert g-a<=fmax(n)
            maxima[n]=max(maxima.get(n,-n),g-a)
            for r in range(max(0,g-a)):
                assert permitted(n,r) and c>=expected_rank(n,r)
                if c==expected_rank(n,r):assert g==a+r+1
                bestranks[n,r]=min(bestranks.get((n,r),c),c)
            C['small_connected_exact']+=1
        # For k>=3, increasing k never changes weight but may only grow packing.
        for k in product(*(range(v,max(v,3)+1) for v in D)):check_marked(A,k)
    for n in range(2,8):
        for r in range(2):
            assert ((n,r) in bestranks)==permitted(n,r)
            if (n,r) in bestranks:assert bestranks[n,r]==expected_rank(n,r)
        assert maxima[n]==fmax(n)
    print('atlas maxima and rank minima by exact order',sorted(maxima.items()),sorted(bestranks.items()))
def square_skeleton(q,shape):
    if not q:return (2, [(0,1)], [0,1], [])
    E=[];cols=[];ports=[list(range(4*i,4*i+4)) for i in range(q)]
    for i in range(q):
        a,b,c,d=ports[i]
        E+= [(a,b),(b,c),(c,d),(d,a)]
        cols.append((a,b,c,d))
    for x,y in shape:
        E.append((ports[x].pop(0),ports[y].pop(0)))
    i=4*q; leaves=[]
    for row in ports:
        for x in row:E.append((x,i));leaves.append(i);i+=1
    assert i==6*q+2
    return i,E,leaves,cols
def witness(r,s,shape=None):
    q=3*r
    if shape is None:shape=[(i,i+1) for i in range(q-1)]
    n,E,L,F=square_skeleton(q,shape)
    x=L[0]
    q_upp=2*q
    if s==0: omit={v for a,_,b,_ in F for v in (a,b)}  # opposite pair in each square
    elif r==0 and s==1:return 3,3,1,2,1
    elif r==0 and s==2:return 4,3,0,3,2
    elif s==1:raise ValueError('forbidden n')
    elif s==2:
        E.extend([(x,n),(x,n+1),(n,n+1)])
        omit={v for a,_,b,_ in F for v in (a,b)}|{n}
        q_upp+=1
    else:
        E+=[(x,n)]+[(n,n+i) for i in range(1,s)]
        omit={v for a,_,b,_ in F for v in (a,b)}|{n}
        q_upp+=1
    A=graph(n+s,E);n,m,D=counts(A);p=len(omit);c=m+1-n;a=ann(A)
    assert len(tuple(components(A,(1<<n)-1)))==1
    assert c==expected_rank(n,r)
    selected=sum(1<<v for v in omit)
    assert all((A[v]&selected).bit_count()+2<=D[v] for v in omit)
    # Every square contributes ≤2 omitted vertices even granting all external
    # neighbors retained, and omitted vertices must have two distinct neighbors retained.
    for Q in F:
        enc=sum(1<<v for v in Q)
        assert max(z.bit_count() for z in masks(enc) if all((A[v]&z).bit_count()+2<=D[v] for v in elems(z)))==2
    if s:
        # Terminal leaf x is the only old degree change; prove gadget costs ≤1.
        ext=[x]+list(range(n-s,n))
        enc=sum(1<<v for v in ext)
        assert max(z.bit_count() for z in masks(enc) if all((A[v]&z).bit_count()+2<=D[v] for v in elems(z)))==1
    assert p==q_upp
    g=n-p
    assert g-a==1+r
    if r<=1 and s<=4:assert ordinary(A)==g
    return n,m,c,g,a
def selected():
    # Exhaustively verify the three tiny connected witnesses and nonwitness.
    for name,n,E,expect in [
        ('K2',2,[(0,1)],(2,1)),('P3',3,[(0,1),(1,2)],(2,2)),
        ('K3',3,[(0,1),(1,2),(0,2)],(2,1)),('P4',4,[(0,1),(1,2),(2,3)],(3,2))]:
        G=graph(n,E);assert (ordinary(G),ann(G))==expect;print(name,expect)
    # No universal statement about all graphs with the rank/order of a positive-gap witness.
    G=graph(20,list(combinations(range(4),2))+[(0,i) for i in range(4,20)])
    assert counts(G)[:2]==(20,22) and ordinary(G)==ann(G)==18
    print('same n,m,c but not the gap',20,22,3,18,18)
    # Two marked C4s joined by a bridge, possibly enlarged via a leaf.
    base=[(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4)]
    check_marked(graph(8,base),(3,)*8)
    check_marked(graph(9,base+[(2,8)]),(3,)*8+(1,))
    check_marked(graph(8,base+[(1,5)]),(3,)*8)
    G=graph(8,base)
    for v in range(8):
        for increased in (4,5,6):
            k=tuple(increased if v==x else 3 for x in range(8))
            check_marked(G,k)
            C['raised_label_cases']+=1
    for b in ((4,3,3,3),(3,3,3,3),(2,3,3,3),(0,)):
        G=graph(len(b),[(0,1),(1,2),(2,3),(3,0)] if len(b)==4 else [])
        check_marked(G,b)
    # Every one-leaf augmentation of a canonical 20-vertex threshold graph:
    # finite stress only, not a proof that all graphs of order 21 fail.
    b,E,_,_=square_skeleton(3,[(0,1),(1,2)])
    gaps=[ordinary(graph(b+1,E+[(i,b)]))-ann(graph(b+1,E+[(i,b)])) for i in range(b)]
    assert max(gaps)<=1; print('one-leaf augmentations of order-20 chain',Counter(gaps))
    # Branching minimum-order shape with degree four at square node zero.
    q=6;star=[(0,1),(0,2),(0,3),(0,4),(4,5)]
    print('branching minimum-order witness',witness(2,0,star))
    for r in range(31):
        for s in (0,2,3,4,5,6):
            out=witness(r,s)
            C['explicit_gap_certificates']+=1
            if r<=3 and s<=3:print('boundary witness',r,s,*out)
    for n in range(2,755):
        for r in range(43):
            assert permitted(n,r)==(r+1<=fmax(n))
    for r in (1,2,3):
        n=18*r+3
        assert not permitted(n,r)
        out=witness(r-1,19)
        assert out[0]==n and out[3]-out[4]==r
        print('excluded high threshold order / lower-gap witness',n,r,*out)
small()
selected()
for k,v in sorted(C.items()):print(k,v)
print('PASS')
