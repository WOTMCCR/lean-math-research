"""Negative controls for the public Lake comparator on pre-generated exports.
Original challenge and proof are read-only; this writes only isolated disposable test files."""
import datetime,hashlib,json,os,pathlib,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parents[1]
exports=Path(sys.argv[1]).resolve()
cfg=json.loads((root/'comparator.json').read_text())
assert not cfg['definition_names']
src=(root/'Challenge.lean').read_text()
prefix=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'
cfg.pop('enable_nanoda',None)
cfg['external_kernels']={k:[str(prefix/f)] for k,f in [('nanoda','nanoda_bin'),('con-ron','con-ron')]}
prim='Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'.split()
print(datetime.datetime.now(datetime.timezone.utc).isoformat(),flush=True)
print('Controls only: original exports unchanged; all modified data in temporary directories.',flush=True)
for name in ['Challenge','Solution']:
 p=exports/(name+'.ndjson')
 with p.open('rb') as f:print(p.name,hashlib.file_digest(f,'sha256').hexdigest(),flush=True)
def control(label,before,after,expect):
 print(label,flush=True)
 with tempfile.TemporaryDirectory(prefix='negative-') as d:
  tmp=Path(d)
  control_cfg=cfg.copy()
  if before:
   assert src.count(before)==1
   (tmp/'Challenge.lean').write_text(src.replace(before,after))
   env=os.environ.copy()
   env['LEAN_PATH']=str(tmp)+os.pathsep+env['LEAN_PATH']
   subprocess.run(['lean','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o','Challenge.olean','Challenge.lean'],cwd=tmp,env=env,stdout=subprocess.DEVNULL,check=True)
   challenge=tmp/'Challenge.ndjson'
   with challenge.open('wb') as f:subprocess.run(['leanexport','Challenge','--','Quot','Quot.mk','Quot.lift','Quot.ind',*cfg['theorem_names'],*cfg['permitted_axioms'],*prim],stdout=f,check=True,cwd=tmp,env=env)
  else:
   challenge=exports/'Challenge.ndjson'
   control_cfg['permitted_axioms']=[a for a in cfg['permitted_axioms'] if a!='Classical.choice']
  config=tmp/'local.json'
  config.write_text(json.dumps(control_cfg)+'\n')
  p=subprocess.run(['lake','comparator','--config',config,'--challenge-from-export',challenge,'--solution-from-export',exports/'Solution.ndjson'],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  print(p.stdout.strip().replace(str(tmp),'$TMP'),'exit',p.returncode,flush=True)
  assert p.returncode and expect in p.stdout
control('Change the threshold in the reduction.',
        '1 ↔ r ≤ width G','1 ↔ r < width G','theorem statement do not match')
control('Change the upper endpoint of the entire interval.',
        '111*t + 6*k + 17 + i.val','111*t + 6*k + 18 + i.val','theorem statement do not match')
control('Modify the exchanged pair condition.',
        'ij.1 ≠ ij.2 ∧ ¬G.Adj ij.1 ij.2','ij.1 ≠ ij.2 ∧ G.Adj ij.1 ij.2','Const does not match')
control('Change the layer time in the message recursion.',
        'fun x => step i (states J z step i x)','fun x => step (i+1) (states J z step i x)','Const does not match')
control('Changed 2-domination predicate: strict rather than weak demand.',
        'k ≤ (D.filter (G.Adj v)).card','k < (D.filter (G.Adj v)).card','Const does not match')
control('Changed annihilation predicate: strict rather than weak threshold.',
        'Multiset.sum S ≤ limit','Multiset.sum S < limit','Const does not match')
control('Changed permissions only: disallow classical choice.',None,None,'Illegal axiom')
print('PASS: all seven altered inputs were rejected for the intended reason.')
print(datetime.datetime.now(datetime.timezone.utc).isoformat())
