import gzip,itertools,random
from collections import Counter
from pathlib import Path
from sys import argv
from math import comb
DATA=Path(argv[1])
awit=DATA/'atlas.dat.gz'
def graph(n,E):
    A=[set() for i in range(n)]
    for u,v in E:
        assert 0<=u<n and 0<=v<n and u!=v and u not in A[v]
        A[u].add(v);A[v].add(u)
    return A
def connected(A):
    if not A:return False
    see={0};queue=[0]
    while queue:
        i=queue.pop()
        for j in A[i]-see:see.add(j);queue.append(j)
    return len(see)==len(A)
def atlas():
    for spec in gzip.decompress(awit.read_bytes()).decode().split('GRAPH ')[1:]:
        name,head,*body=spec.splitlines()
        n=int(head.split()[1])
        if n<2:continue
        A=graph(n,(tuple(map(int,line.split())) for line in body if line))
        if connected(A):yield A,name
def gamma2(A):
    U=set(range(len(A)))
    forced={i for i,N in enumerate(A) if len(N)<2}
    V=sorted(U-forced)
    for k in range(len(V)+1):
        for S in itertools.combinations(V,k):
            D=forced|set(S)
            if all(len(A[x]&D)>=2 for x in U-D):return len(D)
    raise AssertionError()
def annihilation(A):
    D=sorted(map(len,A)); m=sum(D)//2
    a=t=0
    for di in D:
        if t+di>m:return a
        a+=1;t+=di
    return a
def basereports(A,g,a):
    n=len(A);m=sum(map(len,A))//2;c=m+1-n;l=sum(len(N)==1 for N in A)
    assert g<=a+1+c//3 and 2*g<=m+l+1
    for d in range(2,n+2):
        assert n+d*g<=d*n+sum(max(0,len(N)-d) for N in A)+2
    d=sorted(map(len,A))[a]
    if d>=3:assert d*g+n<=d*(a+1)+m+1
    return c,g-a
def chain(c):
    E=[]
    p=0 # predecessor is the left end leaf then the previous opposite corner
    for i in range(c):
        a,b,d,e,h,j=range(6*i+1,6*i+7)
        E.extend([(p,a),(a,b),(b,d),(d,e),(e,a),(b,h),(e,j)])
        p=d
    E.append((p,6*c+1))
    return graph(6*c+2,E)
def witness(c):
    A=chain(c)
    assert connected(A)
    S={0,6*c+1}
    for i in range(c):S.update((6*i+2,6*i+4,6*i+5,6*i+6))
    assert len(S)==4*c+2
    assert all(len(A[i] & S)>=2 for i in set(range(len(A)))-S)
    a=annihilation(A)
    assert a==(11*c+5)//3 and 4*c+2-a==1+c//3 and sum(map(len,A))//2==7*c+1
    return (len(A),sum(map(len,A))//2,len(S),a)
def ledger(A,order,d,C):
    U=set(range(len(A)))
    S=set();O=set();B=set();T=set()
    add=lambda G,D: len(A[G] & D)
    ex=lambda x:max(0,len(A[x])-d)
    def verify():
        assert O<=S and B<=S-O and T<=O
        assert all(A[x]-(S) for x in B|T)
        assert all(add(x,S-O)+(x in T)>=2 for x in O)
        assert len(S)+(d-2)*len(T)<=d*len(O)+sum(ex(x) for x in S)+len(B)
    verify()
    for i,x in enumerate(order[:-1]):
        assert A[x]-S
        b,t=add(x,B),add(x,T)
        assert b+t+1<=len(A[x])
        B=B-A[x]
        if t>0 or b==0:
            assert b<=(d-2)*t+ex(x)
            T=T-A[x]
            B.add(x)
            C['keep_settled_promises']+=t
            C['keep_credits_spent']+=b
            C['keep']+=1
        else:
            assert 1+(d-2)*(b==1)<=d+ex(x)-b
            O.add(x)
            if b==1:T.add(x);C['omit_waiting']+=1
            else:C['omit_two_old']+=1
        S.add(x)
        verify()
    x=order[-1];assert S==U-{x} and B|T<=A[x]
    if not T and len(B)>=2:O.add(x);C['last_omit']+=1
    else:C['last_keep']+=1
    assert all(add(v,U-O)>=2 for v in O)
    assert len(U)+d*(len(U)-len(O))<=d*len(U)+sum(ex(x) for x in U)+2
def main():
    for c in (0,1,2,3,4):
        A=chain(c)
        n,m,g,a=witness(c)
        assert gamma2(A)==g
        print('Explicit chain and independent brute optimum',c,n,m,g,a,g-a)
    for c in range(121):witness(c)
    print('Explicit constructive chain upper and degree-prefix checks c=0..120 PASS')
    C=Counter();samples=0;gaps={};rng=random.Random(522921)
    for A,name in atlas():
        g,a=gamma2(A),annihilation(A)
        c,gap=basereports(A,g,a)
        gaps[c]=max(gap,gaps.get(c,-10**6))
        samples+=1
        n=len(A)
        if n<=5:
            for p in itertools.permutations(range(n)):
                if any(not (A[p[i]] & set(p[:i])) for i in range(1,n)):continue
                for d in range(2,n+2):ledger(A,tuple(reversed(p)),d,C)
        else:
            for _ in range(8):
                p=[rng.randrange(n)]
                while len(p)<n:
                    C0=set().union(*(A[v] for v in p))-set(p)
                    p.append(rng.choice(sorted(C0)))
                for d in (2,3,n):ledger(A,tuple(reversed(p)),d,C)
    print('Atlas connected n=2..7 graphs:',samples, 'maximum observed gaps',gaps)
    for k,v in sorted(C.items()):print('frontier audit',k,v)
    assert all(C[k]>0 for k in ('keep_settled_promises','omit_waiting','omit_two_old','last_omit','last_keep'))
    print('PASS')
main()

