"""Exact small witnesses for the fixed-order theorem. No proof depends on this."""
from itertools import combinations
def sample(r, s, ports=2):
    k = 3*r
    e = []
    n = 4*k
    def leaf(v):
        nonlocal n
        e.append((v,n)); n+=1
    if k == 0:
        n=2
        e=[(0,1)]
    else:
        for i in range(k):
            for j in range(4):
                e.append((4*i+j,4*i+(j+1)%4))
                if j==0 and i: continue
                if j==ports and i+1<k:
                    e.append((4*i+j,4*(i+1)))
                else: leaf(4*i+j)
    assert n==18*r+2
    x=n-1
    if not s: pass
    elif s==1:
        assert r==0
        e.extend([(0,2),(1,2)])
        n+=1
    elif s==2 and r:
        e.extend([(x,n),(n,n+1),(x,n+1)])
        n+=2
    else:
        y=n
        leaf(x)
        for _ in range(s-1):leaf(y)
    assert n==18*r+2+s
    adj=[0]*n
    for a,b in e:
        assert a!=b and not (adj[a]>>b)&1
        adj[a]|=1<<b; adj[b]|=1<<a
    seen=1
    while True:
        old=seen
        for i in range(n):
            if (seen>>i)&1:seen|=adj[i]
        if seen==old:break
    assert seen==(1<<n)-1
    m=len(e); c=m-n+1
    deg=[s.bit_count() for s in adj]
    a=max(i for i in range(n+1) if sum(sorted(deg)[:i])<=m)
    nonleaf=[i for i,d in enumerate(deg) if d>1]
    # Enumerate all sets disjoint from compulsory leaves, with true outside-neighbor tests.
    for omit in range(len(nonleaf),-1,-1):
        def ok(U):
            mask=sum(1<<x for x in U)
            return all((adj[v]&~mask).bit_count()>=2 for v in U)
        if any(map(ok,combinations(nonleaf,omit))):break
    g=n-omit
    assert g==a+r+1
    assert c==3*r+int((r==0 and s==1) or (r>0 and s==2))
    bits=[(adj[i]>>j)&1 for i in range(n) for j in range(i)]
    bits += [0]*(-len(bits)%6)
    g6=chr(n+63)+''.join(chr(63+sum(bits[j+i]<<(5-i) for i in range(6))) for j in range(0,len(bits),6))
    print('r',r,'s',s,'ports',ports,'n',n,'m',m,'c',c,'g',g,'a',a,'graph6',g6)
for s in range(21):sample(0,s)
for s in [0,2,3,4,5,7,8,11,13,16,17,18,19]:
    for j in (1,2):sample(1,s,j)
print('PASS: 47 exact checks; these are graph witnesses, not an exhaustive sweep of all graphs.')

