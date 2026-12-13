from itertools import product
from random import Random
from collections import Counter
from pathlib import Path
import gzip, sys
Atlas=Path(sys.argv[1])
cnt=Counter()
def graph(n,edges):
    A=[0]*n
    for x,y in edges:
        assert x!=y and ((A[x]>>y)&1)==0
        A[x]|=1<<y; A[y]|=1<<x
    return tuple(A)
def masks(s):
    t=s
    while True:
        yield t
        if t==0:return
        t=(t-1)&s
def elements(s):
    while s:
        z=s&-s;yield z.bit_length()-1;s^=z
def components(A,s):
    while s:
        seed=s&-s;seen=seed;next_=seed
        while next_:
            v=next_&-next_;next_^=v;u=v.bit_length()-1
            follow=A[u]&s&~seen;seen|=follow;next_|=follow
        yield seen;s^=seen
def edgecnt(A,s):
    return sum((A[v]&s).bit_count() for v in elements(s))//2
def maxpack(A,k,s):
    cand=sum(1<<v for v in elements(s) if k[v]>=2)
    p=-1; opt=[]
    for T in masks(cand):
        x=T.bit_count()
        if x<p:continue
        if all((A[v]&T).bit_count()+2<=k[v] for v in elements(T)):
            if x>p: p=x;opt=[]
            opt.append(T)
    return p,opt
def wt(i):
    return 4 if i<=1 else 9 if i==2 else 14
def crit(A,k,s,p):
    return sum(wt(k[v]) for v in elements(s))-4*edgecnt(A,s)-18*p
def wmid(d,x):
    if x<2:return 0
    return (18-d)*x-d-18*max(0,x-d)
def mid(A,k,d,s,p):
    return sum(wmid(d,k[v]) for v in elements(s))-(18-2*d)*edgecnt(A,s)-18*d*p
def iter_atlas():
    for spec in gzip.decompress(Atlas.read_bytes()).decode().split('GRAPH ')[1:]:
        name,head,*body=spec.splitlines()
        n=int(head.split()[1])
        if not n:continue
        yield graph(n,(tuple(map(int,line.split())) for line in body if line))
def labelcheck(A):
    n=len(A);s=(1<<n)-1;D=tuple(x.bit_count() for x in A)
    for d in range(4,9):
        labels=[range(max(0,v),max(d,v)+1) for v in D]
        for _ in range(8):
            k=tuple(rng.choice(rs) for rs in labels)
            p,_=maxpack(A,k,s)
            assert mid(A,k,d,s,p)<=0,(A,k,d,s,p,mid(A,k,d,s,p))
            cnt['mid_random_label_assignments']+=1
    if len(tuple(components(A,s)))!=1:return
    if n>=2:
        p,_=maxpack(A,D,s); g=n-p; m=edgecnt(A,s); c=m+1-n
        a=0; now=0
        for x in sorted(D):
            if now+x>m:break
            now+=x;a+=1
        assert 18*g<=18*a+n+16
        if g>a:
            r=g-a-1
            assert 18*r+2<=n and 21*r+1<=m and 3*r<=c
        if max(D)>=3:
            for d in range(3,12):
                E=sum(max(0,x-d) for x in D)
                assert 18*m-18*E-d*n-18*d*p<=18-2*d
        cnt['connected_atlas_order_endpoints']+=1
    for k in product(*(range(d,max(d,3)+1) for d in D)):
        p,opt=maxpack(A,k,s)
        F=crit(A,k,s,p)
        assert F<=4
        cnt['critical_saturated_label_assignments']+=1
        forced=s
        for T in opt:forced &= T
        for x in elements(forced):
            cnt['forced_markers']+=1
            assert F<=wt(k[x])-18
            if F>=-7:
                cnt['forced_high_potential']+=1
                assert k[x]>=3 and any((T&A[x])==0 for T in opt)
        for x in range(n):
          for y in elements(A[x] & ((1<<x)-1)):
            B=list(A);B[x]^=1<<y;B[y]^=1<<x
            pp=list(components(B,s))
            if len(pp)!=2:continue
            cx,cy=pp if (pp[0]>>x)&1 else pp[::-1]
            p1,w1=maxpack(A,k,cx);p2,w2=maxpack(A,k,cy)
            assert p1+p2-p in (0,1)
            cnt['labeled_bridge_splits']+=1
            if p1+p2>p:
                cnt['bridge_one_loss']+=1
                fx,fy=crit(A,k,cx,p1),crit(A,k,cy,p2)
                assert all((T>>x)&1 for T in w1) and all((T>>y)&1 for T in w2)
                assert max(fx,fy)<=-4 and min(fx,fy)<=-8
                assert F==fx+fy-4+18 and F<=2
rng=Random(64101901)
for A in iter_atlas():labelcheck(A)
for k,v in sorted(cnt.items()):print(k,v)
assert cnt['bridge_one_loss'] and cnt['forced_high_potential']
assert cnt['connected_atlas_order_endpoints']==995
A=graph(5,[(0,1),(0,2),(0,3),(0,4)])
p,_=maxpack(A,tuple(x.bit_count() for x in A),31)
total=min(T.bit_count() for T in masks(31) if all(x&T for x in A))
assert 5-p==4 and total==2
print('ordinary-vs-total sentinel K1,4: ordinary gamma2 4, total gamma 2')
# Odd-cut triangle-free local witness where parity credit matters.
A=graph(5,[(0,1),(1,2),(2,3),(3,4),(4,0),(1,3)])
k=(2,3,2,3,3); T=(1<<0)|(1<<1)|(1<<4); S=31; Z=S^T
cross=sum((A[v]&Z).bit_count() for v in elements(T))
Wt=sum(wt(k[v]) for v in elements(T))
charge=4*(edgecnt(A,T)+cross-cross//2)
assert (cross,Wt,charge)==(3,37,16)
assert Wt-2*sum(A[v].bit_count() for v in elements(T))-18==5
assert Wt-charge-18==3
print('d=3 odd-cut diagnostic: unrounded 5, rounded 3')
# d=4 K3,3 and its residual-edge variant.
for extra in (False,True):
    A=graph(6,[(x,y) for x in (0,4,5) for y in (1,2,3)]+([(4,5)] if extra else []))
    T,Aselected,F,S=15,14,48,63; k=(4,)*6
    k_red=tuple(k[x]-(A[x]&Aselected).bit_count() for x in range(6))
    assert k_red[4:]==(1,1)
    pR,_=maxpack(A,k_red,F); p,_=maxpack(A,k,S)
    assert pR==0 and p>=4
    phir=mid(A,k_red,4,F,pR)
    assert phir==(-10 if extra else 0)
    print('d=4 two-surcharge K3,3' + (' + residual edge' if extra else ''), 'residual phi',phir, 'rebuilt packing',p)
# Independent square-chain witness, using exact local subset minima for exact g.
def chain(r):
    c=3*r
    E=[];old=0
    for i in range(c):
        a,b,d,e,h,j=range(6*i+1,6*i+7)
        E.extend([(old,a),(a,b),(b,d),(d,e),(e,a),(b,h),(e,j)])
        old=d
    E.append((old,6*c+1))
    return graph(6*c+2,E)
def analyze_chain(r):
    A=chain(r);n=len(A);S=(1<<n)-1;m=edgecnt(A,S);c=m+1-n
    deg=list(map(int.bit_count,A))
    assert len(tuple(components(A,S)))==1
    a=0;su=0
    for d in sorted(deg):
        if su+d>m:break
        a+=1;su+=d
    retain={0,n-1}
    for i in range(c): retain.update(6*i+j for j in (2,4,5,6))
    R=sum(1<<x for x in retain)
    assert all((A[v]&R).bit_count()>=2 for v in elements(S^R))
    forced=sum(d==1 for d in deg)
    # Exhaust all 16 local choices on each square; even granting its four
    # outside neighbors all retained, fewer than two internal choices fails.
    for i in range(c):
        J=15<<(6*i+1)
        arr=[z.bit_count() for z in masks(J) if all((A[v]&(z|(S^J))).bit_count()>=2 for v in elements(J^z))]
        assert min(arr)==2
    g=forced+2*c
    assert g==len(retain) and ((n,m,c,g,a)==(18*r+2,21*r+1,3*r,12*r+2,11*r+1))
    return (n,m,c,g,a)
for r in range(31):
    x=analyze_chain(r)
    if r in (0,1,2,3,5,30):print('joint chain exact',r,x)
for N in range(2,18*30+2):
    r=(N-2)//18
    assert 18*r+2<=N<18*(r+1)+2 and 1+r==(N+16)//18
for r in range(31):
    for dN,dM,dC in product((-1,0,1),repeat=3):
        N,M,C=18*r+2+dN,21*r+1+dM,3*r+dC
        if min(N,M,C)<0:continue
        assert (18*r+2<=N and 21*r+1<=M and 3*r<=C)==(min(dN,dM,dC)>=0)
print('PASS')
