"""Rebuild labelled edges independently and compare with the reviewed Python helper. Pass the scripts/ directory."""
import sys
from itertools import permutations,product
from hashlib import sha256
from pathlib import Path
from direct_domination import board
source=Path(sys.argv[1])/'transform.py'
print('transform.py sha256',sha256(source.read_bytes()).hexdigest())
sys.path.insert(0,str(source.parent))
import transform
assert source.resolve()==Path(transform.__file__).resolve()
def check(p,R):
    expected=board(p,R)
    layers,cfg=transform.board({'permutations':p,'R':R})
    assert len(expected)==cfg['n']
    actual=[set() for i in range(len(expected))]
    for x,y in transform.edges(layers,cfg):
        assert x!=y and y not in actual[x]
        actual[x].add(y)
        actual[y].add(x)
    assert cfg['m']==sum(map(len,expected))//2 and actual==expected

count=0
for d,bound in [(1,5),(2,4)]:
    for n in range(2,bound+1):
        pp=[p for p in permutations(range(n)) if all(v!=u for v,u in enumerate(p))]
        for t in product(pp,repeat=d):
            check(t,1)
            count+=1
for n,R,options in [(7,1,[(1,1,1),(1,2,2),(1,2,3)]),(9,2,[(1,2,3,4),(1,2,3,3),(1,2,2,2),(1,1,1,1)])]:
    for jumps in options:
        check([[(i+j)%n for i in range(n)] for j in jumps],R)
        count+=1
print('PASS:',count,'complete labelled output graphs agree with the separate implementation.')
