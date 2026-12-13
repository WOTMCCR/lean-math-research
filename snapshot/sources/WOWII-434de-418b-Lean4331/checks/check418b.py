"""Exhaustive, independent finite sanity check. Not a substitute for the Lean proof."""
import itertools, json, sys
def ints(k):
    while k:
        b = k & -k
        yield b.bit_length()-1
        k ^= b
def submasks(mask):
    t=mask
    while t:
        yield t
        t=(t-1)&mask
def test(n):
    count=sets=strict=tight=original=otr=0
    witness=None
    pairs=list(itertools.combinations(range(n),2))
    V=(1<<n)-1
    parts=[list(submasks(m)) for m in range(1<<n)]
    for graph in range(1<<len(pairs)):
        count+=1
        nb=[0]*n
        for j in ints(graph):
            x,y=pairs[j]
            nb[x]|=1<<y
            nb[y]|=1<<x
        active=sum(1<<x for x in range(n) if nb[x])
        N=[0]*(V+1)
        edge=[0]*(V+1)
        indep=[0]*(V+1)
        paths=[0]*(V+1)
        cover=[0]*(V+1)
        i=n
        for m in range(1,V+1):
            b=m&-m
            j=b.bit_length()-1
            r=m^b
            N[m]=N[r]|nb[j]
            edge[m]=edge[r]+(nb[j]&r).bit_count()
            indep[m]=max(indep[r],1+indep[r&~nb[j]])
            if edge[m]==0 and m|N[m]==V:
                i=min(i,m.bit_count())
            paths[m]=m if m==b else sum(1<<q for q in ints(m) if nb[q] & paths[m^(1<<q)])
            cover[m]=1 if paths[m] else 1+min(cover[m^t] for t in parts[m] if t&b and paths[t])
        p=cover[V]
        low=min(x.bit_count() for x in nb)
        A0=sum(1<<x for x in range(n) if nb[x].bit_count()==low)
        reached=1
        while N[reached]|reached!=reached: reached|=N[reached]
        for A in (0,*parts[active]):
            sets+=1
            e=edge[N[A]]
            old=indep[V^A]+e*p
            new=indep[V^A]+min(e*p,e+p-1)
            if i>new: raise AssertionError([n,graph,A,e,p,i,old,new])
            if old>new: strict+=1
            if new==i: tight+=1
            if n>3 and reached==V and A==A0:
                original+=1
                if old>new:
                    otr+=1
                    if witness is None:
                        witness=dict(edges=[pairs[j] for j in ints(graph)],A=list(ints(A)),i=i,e=e,p=p,
                                     independent=indep[V^A],bound_original=old,bound_stronger=new)
    print(json.dumps(dict(n=n,graphs=count,eligible_A=sets,tight=tight,stronger=strict,
                     original_graphs=original,original_improved=otr,example=witness)),flush=True)
if __name__=='__main__':
    for n in range(1,1+int(sys.argv[1] if len(sys.argv)>1 else 6)): test(n)
