"""Independent literal brute force tests for the optional reader; no proof input."""
from itertools import combinations, accumulate
from collections import Counter
from reduce import chain,reduce_graph
import hashlib,sys

def brute(n,e):
    rows=[0]*n
    for x,y in e:
        rows[x] |= 1<<y
        rows[y] |= 1<<x
    deg=sorted(x.bit_count() for x in rows)
    a=sum(s<=len(e) for s in accumulate(deg))
    opt=[v for v in range(n) if rows[v].bit_count()>=2]
    for k in range(len(opt),-1,-1):
        for vs in combinations(opt,k):
            out=sum(1<<v for v in vs)
            if all((rows[v]&~out).bit_count()>=2 for v in vs):
                g=n-k
                score=sum(min(t,3) for t in deg)-len(e)-3*k-1
                return g,a,score,deg
    raise AssertionError()

def test(n,e):
    g,a,score,deg=brute(n,e)
    expected=(g<=a+1,g==a+1,g-a if g>a else None,score)
    rows=[]
    for r in range(n):
        for seq in (e,list(reversed(e))):
            v=reduce_graph(n,seq,r)
            assert (v['holds'],v['equality'],v['gap_if_positive'],v['net'])==expected,(n,e,r,expected,v)
            rows.append(v)
    assert all(v['eligible']==rows[0]['eligible'] and g<=a+1+v['eligible']//3 for v in rows)
    return (g,a,deg,rows[0]['eligible'],score,{v['hot'] for v in rows})

n,e=chain(3);e += [(0,20),(20,21),(20,22)];n+=3
f=e.copy();f[f.index((2,3))]=(2,20);f[f.index((0,20))]=(3,0)
x,y=test(n,e),test(n,f)
assert x[:2]==(16,14) and y[:2]==(15,14) and x[2:4]==y[2:4] and x[3]==3
print('Twin examples, 23 vertices, 25 edges, each root and both edge orders:')
print('G',e,'(g,a,degrees,eligible,net,hot counts)',x)
print('H',f,'(g,a,degrees,eligible,net,hot counts)',y)

def g6(data):
    n=data[0]-63
    if not 2<=n<=9:raise ValueError('expected small connected graph6 input')
    bits=(bool((x-63)&(1<<k)) for x in data[1:] for k in range(5,-1,-1))
    return n,[(i,j) for i in range(n) for j in range(i) if next(bits)]

for file in sys.argv[1:]:
    data=open(file,'rb').read();count=Counter()
    for line in data.splitlines():
        n,e=g6(line)
        count['inputs']+=1
        if len(e)>(3*n-3)//2:continue
        try:reduce_graph(n,e)
        except ValueError:continue
        g,a,deg,eligible,score,hs=test(n,e)
        count['accepted']+=1
        count['certificates']+=2*n
        count['varying_hot']+=len(hs)>1
        count['equality']+=g==a+1
    print(hashlib.sha256(data).hexdigest(),dict(count))
print('PASS: literal subset tests agree with color rules for every accepted graph and tested order.')
