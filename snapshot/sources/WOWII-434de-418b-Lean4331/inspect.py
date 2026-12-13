from pathlib import Path
import re,hashlib,json,sys
root=Path(__file__).resolve().parent
fc=Path(sys.argv[1]).resolve()
sha='9bc65daced6ad17f08f3fada894af359ce75c38b'
assert (fc/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
pkg=next(x for x in json.loads((fc/'lake-manifest.json').read_text())['packages'] if x['name']=='mathlib')
assert pkg['rev']=='0df444a360eaa60ab8c11dca51a86af692955474'
tree=json.loads((root/'upstream.json').read_text())
assert tree['sha']==sha
for item in tree['files']:
 raw=(fc/item['path']).read_bytes()
 assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==item['sha'], item['path']
print('Git blob checks:',len(tree['files']),'files from',sha)
for filename in ('AllDirect.lean','Proofs.lean'):
 raw=(root/filename).read_text()
 assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|of_decide_true|exact\?|sorryAx)\b',raw)
 for key in ['418b','434d','434e']:
  src=(fc/('FormalConjectures/WrittenOnTheWallII/GraphConjecture'+key+'.lean')).read_text()
  sig=re.search(r'theorem conjecture'+key+r'\b[\s\S]*? := by\n',src).group(0)
  assert raw.count(sig)==1
  ns='WrittenOnTheWallII.GraphConjecture'+key
  if filename=='AllDirect.lean':
   start=src.index('namespace '+ns); stop=src.index('  sorry')
   assert src[start:stop] in raw
  print(filename,'verbatim',ns+'.conjecture'+key)
 print(filename,'sha256',hashlib.sha256(raw.encode()).hexdigest())
