#!/usr/bin/env python3
"""Read only names/headers of a Lean 4.36 export. The external kernels check every proof."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json,sys
STANDARD={'propext','Classical.choice','Quot.sound'}
ROOTS='PerfectCuboid.BrickPrimePower.no_brick_eq PerfectCuboid.BrickPrimePower.no_equation PerfectCuboid.BrickPrimePower.conjecture_E EulerBrick.IsEulerBrick.no_prime_power EulerBrick.IsEulerBrick.no_twice EulerBrick.IsEulerBrick.two_prime_factors EulerBrick.sharp_odd EulerBrick.sharp_even'.split()
def audit(p):
 names={0:''}; seen=Counter(); ax=set(); counts=Counter(); h=sha256()
 lines=0
 with Path(p).open('rb') as f:
  for line in f:
   lines+=1
   h.update(line)
   if lines==1:
    mv=json.loads(line)['meta'];assert mv['lean']['version']=='4.36.0',mv
    assert mv['lean']['githash']=='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9',mv
    continue
   if line.startswith(b'{"in":'):
    obj=json.loads(line); n=obj['in']
    item=obj.get('num') or obj['str']
    pre=names[item['pre']]
    s=item['str'] if 'str' in item else str(item['i'])
    assert n not in names
    names[n]=(pre+'.' if pre else '')+s
    continue
   if not line.startswith((b'{"axiom":',b'{"thm":',b'{"def":',b'{"inductive":',b'{"opaque":',b'{"quot":')):
    continue
   obj=json.loads(line);kind,d=next(iter(obj.items()));counts[kind]+=1
   assert b'"isUnsafe":true' not in line and b'"safety":"unsafe"' not in line
   if kind=='axiom':
    n=names[d['name']];assert n in STANDARD,n
    ax.add(n)
   elif kind=='thm':
    n=names[d['name']]
    if n in ROOTS:seen[n]+=1
 assert ax==STANDARD,ax
 assert seen==Counter(ROOTS),seen
 print('export',Path(p).name,Path(p).stat().st_size,'bytes',lines,'lines',h.hexdigest())
 print('declaration groups',dict(counts))
 print('axioms',', '.join(sorted(ax)))
 for n in ROOTS:print('verified theorem in export:',n)
 print('PASS: eight requested theorem roots and exactly three standard axioms.')
if __name__=='__main__':
 if not __debug__:raise SystemExit('Python assertions required')
 audit(sys.argv[1])
