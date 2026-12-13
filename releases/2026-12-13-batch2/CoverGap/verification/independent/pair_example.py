"""Exact connectivity, 68-sheet-position quotient, and domination values for two fixed graphs."""
from collections import Counter
from direct_domination import board, test

def signature(layers):
    g=board(layers,1)
    cells=[('path',j,0,0) for _ in range(4) for j in range(26)]
    cells+=[('ring',j,0,0) for _ in range(4) for j in range(10)]
    for v in range(144,len(g)):
        (parent,)=g[v]
        a,b,_,_=cells[parent]
        cells.append((a,b,1,sorted(w for w in g[parent] if w>=144).index(v)))
    quotient={}
    assert Counter(map(len,g))=={1:128,3:144}
    assert len(g)==272 and sum(map(len,g))==560
    assert set(Counter(cells).values())=={4}
    for cell,nbrs in zip(cells,g):
        row=sorted(cells[v] for v in nbrs)
        assert len(row)==len(set(row))
        assert quotient.setdefault(cell,row)==row
    seen=set()
    queue=[0]
    while queue:
        v=queue.pop()
        if v not in seen:
            seen.add(v)
            queue.extend(g[v]-seen)
    assert len(seen)==272 and len(quotient)==68
    return quotient

if __name__=='__main__':
    answers=[]
    for j in [1,2]:
        layers=[[(i+k)%4 for i in range(4)] for k in (1,j)]
        g,a,width=test(layers,1)
        tab=signature(layers)
        print(f'n=4 d=2 R=1 shifts=(1,{j}) U=272 E=280 F=128 N=144 g={g} a={a} width={width}')
        if answers:assert prev==tab
        prev=tab
        answers.append((g,a))
    assert answers==[(178,178),(179,178)]
    print('PASS: same refined 68-cell quotient and annihilation; different exact 2-domination and equality labels.')
