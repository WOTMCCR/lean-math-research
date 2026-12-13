#!/usr/bin/env python3
from pathlib import Path
if not __debug__:raise SystemExit('Python assertions required')
from hashlib import sha256,sha1
import json,sys,re,subprocess,os
B=Path(__file__).resolve().parent
def sha(path): return sha256(path.read_bytes()).hexdigest()
def git(p,*args):return subprocess.check_output(['git','-C',str(p)]+list(args),text=True).strip()
def match(src,pat):return re.search(pat,src,re.M).group(0)
def statements(fc,y):
 f=fc/'FormalConjectures/Wikipedia/EulerBrick.lean'
 b=y/'LeanPlayground/PerfectCuboid/Basic.lean'
 q=y/'LeanPlayground/PerfectCuboid/BrickPrimePower.lean'
 assert sha(f)=='39300c3a0907baf39195149121d2c8442745be95faff68165908b06da6e206eb'
 assert sha(b)=='28874551b166e4e19e50c4114da70a97db1b2b86301c2a12e0f06d9574b16cf7'
 assert sha(q)=='6ddfd16f07380a2ee51cd16e426a0ae35a704ca9ce8a4352225c23e6dee86446'
 for tag,file,reference in [('def IsEulerBrick','Foundation',f),('def IsPerfectCuboid','Foundation',f),
  ('structure IsEulerBrick','Source',b),('def BrickEq','BrickReduction',q)]:
  definition=match((B/'proof'/(file+'.lean')).read_text(),'^'+tag+r' [^\n]*\n(?: +[^\n]+\n)+')
  assert definition in reference.read_text(),tag
  print('VERBATIM',tag,file)
 sides=match(q.read_text(),r'^theorem exists_isEulerBrick_prime_pow_iff [^\n]*\n[^\n]+').split(' :\n    ')[1].split(' := by')[0].split(' ↔ ')
 src=(B/'proof/ConjectureE.lean').read_text()
 assert len(sides)==2
 for term,side in zip(['conjecture_E','no_equation'],sides):
  target='¬ '+side.removeprefix('(').removesuffix(')') if side.startswith('(') else '¬ '+side
  sig=match(src,'^theorem '+term+r' [^\n]*\n[^\n]+').split(' := by')[0]
  assert sig=='theorem '+term+' {p : ℕ} (hp : p.Prime) :\n    '+target,(sig,target)
  print('NEGATION',sig.replace('\n    ',' '))
def audit(m,t):
 assert git(m,'rev-parse','HEAD')=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
 assert not git(m,'status','--porcelain','--untracked-files=no')
 assert sha(m/'lake-manifest.json')=='11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5'
 assert sha(t/'lake-manifest.json')=='bf73715d66e3da6a27f7685738c8f32bec6395c67aea45b4dfe9c6404a72ddc9'
 assert sha(t/'lean-toolchain')==sha(m/'lean-toolchain')=='582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a'
 for p in json.loads((m/'lake-manifest.json').read_text())['packages']:
  pp=m/'.lake/packages'/p['name']
  assert git(pp,'rev-parse','HEAD')==p['rev'],p['name']
  assert not git(pp,'status','--porcelain','--untracked-files=no')
 print('PASS mathlib and pinned dependencies')
 tr=json.loads((B/'pins/matveev-tree.json').read_text())
 assert tr['sha']=='4ecdc9f1dc6bac40a7f61ca41f620b176704e550' and not tr['truncated']
 n=0
 for a in tr['tree']:
  if a['type']!='blob':continue
  data=(t/a['path']).read_bytes()
  assert sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==a['sha'],a
  n+=1
 print('PASS',n,'Matveev source files at',tr['sha'])
 for f in sorted((B/'proof').glob('*.lean')):
  assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx|run_tac|run_cmd)\b",f.read_text()),f
  print(sha(f),f.name)
if __name__=='__main__':
 if len(sys.argv)==3:audit(*map(Path,sys.argv[1:]))
 elif len(sys.argv)==4 and sys.argv[1]=='upstream':statements(*map(Path,sys.argv[2:]))
 else:raise SystemExit('inspect.py mathlib4 lean-matveev-theorem OR inspect.py upstream formal-conjectures lean-playground')
