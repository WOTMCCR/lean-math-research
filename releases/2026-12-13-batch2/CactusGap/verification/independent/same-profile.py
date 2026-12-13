"""Independent verification of the paper's worked pair from its prose specification."""
from collections import Counter
from pathlib import Path
p=Path(__file__).with_name('paint-audit.py')
s=p.read_text();assert s.endswith('all_tests()\n')
exec(compile(s[:-len('all_tests()\n')],p,'exec'), globals())
E={(u,v) for u,S in enumerate(chain(3)) for v in elem(S) if u<v}
E.update({(0,20),(20,21),(20,22)})
F=(E-{(2,3),(0,20)})|{(2,20),(0,3)}
print('graph,n,m,degree_histogram,cycles,rare,g,a,score')
for label,edges,want in [('one',E,(16,14,3)),('two',F,(15,14,0))]:
    A=mk(23,edges);C=rings(A);g=23-qopt(A);a=ann(A)
    rare=sample(A,C,g,36)
    hist=sorted(Counter(map(int.bit_count,A)).items())
    z_minus_l3=sum(min(3,S.bit_count()) for S in A)-len(edges)-3*(23-g)-1
    assert len(edges)==25 and rare==len(C)==3 and hist==[(1,9),(2,1),(3,13)]
    assert (g,a,z_minus_l3)==want
    print(label,len(A),len(edges),hist,len(C),rare,g,a,z_minus_l3)
print('PASS')
