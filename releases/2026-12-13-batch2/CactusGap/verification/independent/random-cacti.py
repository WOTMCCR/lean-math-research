"""Independent stress of multiblock and near-extremal cases beyond unlabeled census."""
from pathlib import Path
from collections import Counter
from random import Random
A0=Path(__file__).with_name('paint-audit.py')
text=A0.read_text()
assert text.endswith('all_tests()\n')
exec(compile(text[:-len('all_tests()\n')],A0,'exec'), globals())
pr=Random(int('0d94be96f5c7cb42',16))
tot=Counter()
def cactus(n):
    edges=[];k=1
    while k<n:
        r=pr.randrange(k)
        if k+2<=n and pr.random()<.75:
            size=pr.randrange(2,min(6,n-k)+1)
            ls=[r]+list(range(k,k+size))
            edges.extend(zip(ls,ls[1:]+ls[:1]))
            k+=size
        else:
            edges.append((r,k));k+=1
    labels=list(range(n));pr.shuffle(labels)
    return mk(n,((labels[x],labels[y]) for x,y in edges))
def trim_or_move_leaf(A,v,ch):
    other=[];adj=A[v];assert adj.bit_count()==1
    n=len(A);P=[x for x in range(n) if x!=v or ch is not None];ren={v:j for j,v in enumerate(P)}
    for x in P:
        for y in elem(A[x]):
            if x<y and x!=v and y!=v:other.append((ren[x],ren[y]))
    if ch is not None:
        assert ch!=v;other.append((ren[v],ren[ch]))
    Q=list(range(len(P)));pr.shuffle(Q)
    return mk(len(P),((Q[x],Q[y]) for x,y in other))
def test(A,label,polls=4):
    n=len(A);Cs=rings(A);g=n-qopt(A);a=ann(A)
    c=sample(A,Cs,g,polls);q=g-a
    tot['graphs checked']+=1
    tot['intact cycles']+=len(Cs)
    tot['additional complete schedules']+=polls
    tot['order maximum']=max(n,tot['order maximum'])
    tot['gap <=0']+=q<=0
    tot['gap =1']+=q==1
    tot['gap >1']+=q>1
    tot['rare cycles >=3']+=c>=3
    if q>1:tot[label+' strict excess']+=1
for _ in range(240):
    test(cactus(pr.randint(8,18)),'random block tree')
for c in range(3,5):
    A=chain(c);test(A,'sharp chain',5)
    leaves=[v for v,x in enumerate(A) if x.bit_count()==1]
    nodes=set(range(len(A)))
    V=[]
    for _ in range(24):
        v=pr.choice(leaves)
        if pr.random()<.5:
            V.append(trim_or_move_leaf(A,v,None))
        else:
            V.append(trim_or_move_leaf(A,v,pr.choice(sorted(nodes-{v}))))
    # For c up to 6 there are only 4c degree-three original candidates; brute
    # over all candidates before each per-schedule comparison is feasible but
    # large, hence do exact independent subset optimization only to c=4.
    if c<=4:
        for P0 in V:test(P0,'mutated chain',3)
for k,v in sorted(tot.items()):print(k,v)
assert tot['graphs checked']==290 and tot['gap >1']>=2
print('PASS')
