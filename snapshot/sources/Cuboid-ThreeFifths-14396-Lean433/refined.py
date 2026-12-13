"""Independent exact-integer arithmetic only; this file is not used by Lean."""
from math import isqrt
from pathlib import Path
from collections import Counter
import sys,json
if not __debug__:raise SystemExit("Use Python without -O")
B=int(sys.argv[1]) if len(sys.argv)>1 else 1_000_000
assert 2<=B<=5_000_000
spf=list(range(2*B+1))
for p in range(2,isqrt(2*B)+1):
    if spf[p]==p:
        for i in range(p*p,2*B+1,p):
            if spf[i]==i:spf[i]=p
def factor(n):
    p=2
    while n>2*B and p*p<=n:
        if n%p==0:
            a=1
            while n%p==0:n//=p;a*=p
            yield p,a
        p=3 if p==2 else p+2
    if n>2*B:
        yield n,n
        return
    while n>1:
        p=spf[n];a=1
        while n%p==0:n//=p;a*=p
        yield p,a
def exceptional(p,m):
    r=2*m*m-p*p
    return (m>512 and p==isqrt(2*m*m) and 0<r<m and 512**2*r<m*m and
        r**27<2**40*m**26 and all(q*q<=m and 23*Q<=m and Q**34<2**17*m**20 for q,Q in factor(m)))
def classify(N):
    pp=list(factor(N))
    assert pp
    p=max(x for x,q in pp);q=max(q for x,q in pp)
    m=N//p
    if q**3>N**2:return 'old whole power'
    if q**11>16*N**7 or p**4>=2*N**2:return 'first packet'
    if p>m and not exceptional(p,m):return 'new exclusion'
    if q**10>32*N**6:return '3/5'
    if p<=m:return 'survives, p<=m'
    if any(Q**18>56*m**10 or Q**26>4096*m**14 for _,Q in factor(m)):return 'cofactor powers'
    return 'surviving arithmetic exception'
counts=Counter()
ex=[]
for N in range(2,B+1):
    c=classify(N)
    counts[c]+=1
    if c=='3/5' and len(ex)<10:ex.append(N)
assert sum(counts.values())==B-1
print('Integers 2..',B,dict(counts))
print('Additional exclusions by 3/5 after the first and window filters',ex)
rows=json.loads((Path(__file__).resolve().parent/'logs/cuboids-examples.json').read_text())
counter=Counter()
strict=[]
for row in rows:
    c={classify(u//2 if u%2==0 else u) for u in row['edges']}
    c0=next((z for z in ['old whole power','first packet','new exclusion','3/5','cofactor powers'] if z in c),'surviving')
    counter[c0]+=1
    if c0=='3/5':strict.append(row['edges'])
assert len(rows)==sum(counter.values())
print('Same 416 primitive Euler bricks:',dict(counter))
print('First five additional brick exclusions solely by 3/5:',strict[:5])
hist=[0]*8;cases=[]
for m in range(1,B+1):
    p=isqrt(2*m*m);r=2*m*m-p*p
    if not (0<r and r**27<2**40*m**26): continue
    hist[0]+=1
    if not r<m:continue
    hist[1]+=1
    if not 512**2*r<m*m:continue
    hist[2]+=1
    if p<2 or spf[p]!=p:continue
    hist[3]+=1
    if any(q*q>m for q,_ in factor(m)):continue
    hist[4]+=1
    if not exceptional(p,m):continue
    hist[5]+=1
    if any(Q**18>56*m**10 for _,Q in factor(m)):continue
    hist[6]+=1
    if any(Q**26>4096*m**14 for _,Q in factor(m)):continue
    hist[7]+=1
    if len(cases)<5:cases.append((m,p,r,p*m))
print('Cofactors 1..',B,'nested survivors:')
for name,n in zip(['density theorem window','r<m','512^2 r<m^2','floor prime','balanced cofactor','whole-power cofactor','cofactor exponent 5/9','cofactor exponent 7/13'],hist):
    print(' ',name,':',n)
print('First five arithmetic survivors (m,p,r,N):',cases)
for j in range(4,21):
    q=3**(5*j);m=3**(3*j)+2;N=q*m
    assert q**3<=N**2 and q**11<=16*N**7 and m**2<=N and q**10>32*N**6
print("Arithmetic separation family j=4..20 confirmed.")
print('These are arithmetic tests, not existence or nonexistence proofs of perfect cuboids.')
