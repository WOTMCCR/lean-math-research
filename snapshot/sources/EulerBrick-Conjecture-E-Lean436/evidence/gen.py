from pathlib import Path
from ast import literal_eval
import sys
mixed = [[int(y) for y in x.split()] for x in Path('step1331.dat').read_text().splitlines()]
fill = dict(literal_eval(Path('fill.dat').read_text()))
for i,(x,t,q,e) in enumerate(mixed):
 assert x == 2*i+3
 if t==0:mixed[i][1:]=fill[x]
def build(lo,hi):
 s = 'import Table\n\nset_option autoImplicit false\nset_option maxHeartbeats 3000000\nset_option maxRecDepth 8000\n\nnamespace PrimeBrick.Cert\n\n'
 for l in range(lo,hi,16):
  h=min(l+16,hi)
  rows=',\n  '.join('(%d,%d,%d)'%(t,q,e) for x,t,q,e in mixed[l:h])
  s+=f'def rows{l} : List Row := [\n  '+rows+']\n\n'
  s+=f'theorem cover{l} : Covered {l} {h} :=\n  checked (rows := rows{l}) (by decide +kernel)\n\n'
 def merge(l,h):
  if h-l==1:return 'cover'+str(lo+16*l)
  m=(l+h)//2
  return '(combine '+merge(l,m)+' '+merge(m,h)+')'
 s+=f'theorem covered : Covered {lo} {hi} :=\n  '+merge(0,(hi-lo+15)//16)+'\n\n'
 s+='#print axioms covered\n\nend PrimeBrick.Cert\n'
 return s
if __name__=='__main__':
 n=int(sys.argv[1])
 Path('Cover.lean').write_text(build(0,n))
