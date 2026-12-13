"""Compare source signatures before kernel checks and exported-term comparison."""
import json, re, hashlib
from pathlib import Path
root=Path(__file__).resolve().parents[1]
cfg=json.loads((root/'comparator.json').read_text())
def comparison(name):
 p=root/(name+'.lean')
 s=p.read_text()
 body=s.split('namespace LinearTransversals')[1]
 assert body.count('namespace ')==0
 assert not re.search(r'\b(def|abbrev|axiom|instance|syntax|notation|macro)\b',body)
 d={}
 for target in cfg['theorem_names']:
  key=target.split('.')[1]
  assert body.count('theorem '+key+' ')==1
  i=body.index('theorem '+key+' ')
  j=body.index(' := by',i)
  d[target]=body[i:j]
  print(name,target,hashlib.sha256(body[i:j].encode()).hexdigest())
 return d
assert comparison('Challenge')==comparison('Solution')
c=(root/'Challenge.lean').read_text()
assert all(m.startswith('Mathlib.') for m in re.findall(r'^public import (\S+)',c,re.M))
assert c.count('sorry')==c.count(' := by sorry')==3
for f in sorted(root.glob('*.lean')):
 if f.name=='Challenge.lean':continue
 s=f.read_text()
 assert not re.search(r'\b(sorry|native_decide|admit|unsafe|axiom|implemented_by|run_tac|ofReduceBool|Challenge)\b',s),f.name
print('PASS: exact signatures; three challenge-only holes; no project-specific statement definitions; proof sources scanned.')
