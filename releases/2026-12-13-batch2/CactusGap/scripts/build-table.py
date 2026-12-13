"""Construct the certified finite coloring table for cycle blocks.
Python is for discovery: Lean checks every local inequality and transition."""
from pathlib import Path
from itertools import product
import sys
ink=['lock','two','one','free']
sig=['force','zero','one','pair']
side=['lit','dark','fixed']
states=[]; edges={}; starts=[]
def add(M,pure):
    p=M[0]
    key=tuple(p-x for x in M),pure
    if key not in states: states.append(key)
    return states.index(key),p
for a in range(4):
    M=[int(i!=2 and j!=2 and 3-a<=(i==0)+(j==0)) for i,j in product(range(3),repeat=2)]
    starts.append(add(M,1 if a==2 else 3))
for i,(loss,pure) in enumerate(states):
    for a in range(4):
        M=[]
        for l,r in product(range(3),repeat=2):
            val=-loss[3*l]
            owed=3-a-int(r==0)
            if r<2 and owed<=1: val=max(val,1-loss[3*l+1+int(owed>0)])
            M.append(val)
        edges[i,a]=add(M,(pure+1)%3 if pure<3 and a==2 else 3)
def signal(loss):
    if loss[4]:return 0
    if not loss[8]:return 3
    if not loss[5] or not loss[7]:return 2
    return 1
def compute(f):
    v=[9999]*len(states)
    for a,(i,t) in enumerate(starts):v[i]=min(v[i],f(a,t))
    for _ in range(len(states)+1):
        for (i,a),(j,t) in edges.items():
            v[j]=min(v[j],v[i]+f(a,t))
    for (i,a),(j,t) in edges.items():
        assert v[j]<=v[i]+f(a,t)
    assert max(v)<1000 and min(v)>=0,(min(v),v)
    return v
vals={d:compute(lambda a,t:d*t-[0,1,min(d-1,2),d-1][a]) for d in (2,3,4)}
slopes=compute(lambda a,t:t-int(a==3))
for i,(loss,pure) in enumerate(states):
    j=signal(loss)
    assert slopes[i]>=int(j==0)
    for d,v in vals.items():
        assert v[i]+int(d==3 and pure==0)>=[d-2,1,0,-1][j],(i,d,j,v[i],loss,pure)
print('states',len(states),'transitions',len(edges),'singletons',starts)
print('pure-C states:',[(i,pure) for i,(_,pure) in enumerate(states) if pure<3])
def gen():
    yield 'module\npublic import XInk\n\n@[expose] public section\nnamespace CGap\n'
    yield '/-- Normalized two-boundary response with a pure-one color flag. -/\ninductive Hue'
    for i in range(len(states)):yield f'| h{i}'
    yield 'deriving DecidableEq, Repr\n'
    yield 'def beginHue : Ink → Hue'
    for a,(i,_) in enumerate(starts):yield f'| .{ink[a]} => .h{i}'
    yield '\ndef paint : Hue → Ink → Hue × ℕ'
    for i in range(len(states)):
        row=', '.join(f'(.h{edges[i,a][0]}, {edges[i,a][1]})' for a in range(4))
        yield f'| .h{i} => fun a => color4 a {row.replace(", (", " (")}'
    yield '\ndef Hue.info : Hue → Sig × ℕ'
    for i,(loss,pure) in enumerate(states):
        yield f'| .h{i} => (.{sig[signal(loss)]}, {pure})'
    yield '\nend CGap'
def aux():
    yield 'module\npublic import XTable\n\n@[expose] public section\nnamespace CGap\n'
    yield 'def Hue.loss : Hue → Side → Side → ℕ'
    for i,(loss,_) in enumerate(states):
        rows=' '.join('(bySide r '+' '.join(map(str,loss[t:t+3]))+')' for t in (0,3,6))
        yield f'| .h{i} => fun l r => bySide l {rows}'
    yield ''
    for d,v in [*vals.items(),('Slope',slopes)]:
        yield f'def Hue.pay{d} : Hue → ℕ'
        for i,t in enumerate(v):yield f'| .h{i} => {t}'
        yield ''
    yield 'end CGap'
root=Path(sys.argv[1])
files={'XTable':('\n'.join(gen())).replace('def beginHue','def color4 {α : Type} : Ink → α → α → α → α → α\n| .lock, a, _, _, _ => a\n| .two, _, a, _, _ => a\n| .one, _, _, a, _ => a\n| .free, _, _, _, a => a\n\ndef beginHue'),
'XCosts':('\n'.join(aux())).replace('def Hue.loss','def bySide : Side → ℕ → ℕ → ℕ → ℕ\n| .lit, a, _, _ => a\n| .dark, _, a, _ => a\n| .fixed, _, _, a => a\n\ndef Hue.loss')}
table=files['XTable']
assert table[table.index('namespace CGap'):].strip() in (root/'CactusDefs.lean').read_text()
assert table[table.index('namespace CGap'):].strip() in (root/'Challenge.lean').read_text()
assert (root/'XCosts.lean').read_text()==files['XCosts'].replace('public import XTable','public import GapTools')+'\n'
print('PASS: regenerated transition and cost tables match both source copies.')
