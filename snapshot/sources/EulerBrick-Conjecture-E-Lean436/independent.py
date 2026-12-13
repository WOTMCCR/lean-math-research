#!/usr/bin/env python3
"""Calibrate each checker, then replay the same transitive export, serially."""
import subprocess,sys,time,os,json,shutil,hashlib
from pathlib import Path
from check_export import audit,ROOTS,STANDARD
B=Path(__file__).resolve().parent
D=B/'out'/'independent'; D.mkdir(parents=True,exist_ok=True)
K={'nanoda':['nanoda_bin'],'con-leche':['con-leche','--verified','--jobs=2'],
   'leanchecker-paranoid':['leanchecker-paranoid','--silent','--from-export'],
   'leanchecker':['leanchecker','--silent','--from-export'],
   'lean4lean':['lean4lean','--import']}
def run(cmd,base=D):
 print('run',*map(str,cmd),flush=True)
 subprocess.run(cmd,cwd=base,check=True)
def export(p,mod,ns,cwd=D):
 with p.open('wb') as f:
  subprocess.run(['leanexport',mod,'--']+ns,stdout=f,cwd=cwd,check=True)
def controls():
 (D/'Calibration.lean').write_text('theorem calibrationTwo : (2 : Nat) = 2 := rfl\ntheorem calibrationThree : (3 : Nat) = 3 := rfl\n')
 run(['lean','-o','Calibration.olean','Calibration.lean'])
 good=D/'good.ndjson';bad=D/'bad.ndjson'
 export(good,'Calibration',['calibrationTwo','calibrationThree'])
 all_rows=[json.loads(line) for line in good.read_text().splitlines()]
 names={row['in']:row['str']['str'] for row in all_rows if 'in' in row and 'str' in row}
 ts=[row['thm'] for row in all_rows if 'thm' in row and names.get(row['thm']['name']) in ('calibrationTwo','calibrationThree')]
 assert len(ts)==2 and ts[0]['type']!=ts[1]['type'] and ts[0]['value']!=ts[1]['value']
 ts[1]['value']=ts[0]['value']
 bad.write_text(''.join(json.dumps(row,separators=(',',':'))+'\n' for row in all_rows))
 print('negative control: replace the second reflexivity proof with the first (different numerals)',flush=True)
 return good,bad
def check(k,p,label):
 cmd=K[k][:]
 path=shutil.which(cmd[0])
 if not path:raise RuntimeError('checker not found: '+k)
 if k=='nanoda':
  c=D/('nanoda-'+label+'.json')
  c.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(p),permitted_axioms=sorted(STANDARD),
   unpermitted_axiom_hard_error=True,num_threads=2,nat_extension=True,string_extension=True)))
  cmd.append(str(c))
 else:cmd.append(str(p))
 start=time.time()
 log=D/(k+'-'+label+'.log')
 with log.open('w') as f:
  env=dict(os.environ);env.pop('LEAN_ABORT_ON_PANIC',None)
  if label!='wrong':env['LEAN_ABORT_ON_PANIC']='1'
  rc=subprocess.call(cmd,cwd=D,stdout=f,stderr=subprocess.STDOUT,env=env)
 msg=log.read_text(errors='replace')[-600:].replace(str(D),'out/independent').replace(str(p),p.name)
 if label=='wrong' and k=='lean4lean':assert 'declaration type mismatch' in msg
 if label=='wrong' and k=='con-leche':assert 'type mismatch' in msg
 if label=='wrong' and k=='nanoda':assert 'def_eq' in msg
 print(k,label,'exit',rc,'%.2fs'%(time.time()-start),msg.strip(),flush=True)
 return rc
def main():
 if not __debug__:raise SystemExit('Python assertions required')
 e=Path(sys.argv[1]).resolve()
 modes=sys.argv[2:] or list(K)
 os.environ['LEAN_PATH']=str(D)+':'+os.environ.get('LEAN_PATH','')
 good,bad=controls()
 for k in modes:
  assert check(k,good,'true')==0,k
  assert check(k,bad,'wrong')!=0,k
 print('PASS: controls.',flush=True)
 if os.getenv('CALIBRATE_ONLY'):return
 if not e.is_file(): export(e,'Sharp',ROOTS,B/'proof')
 audit(e)
 print('Starting serial export replay.',flush=True)
 fail=[]
 for k in modes:
  if check(k,e,'full')!=0:fail.append(k)
 if fail:raise SystemExit('failed: '+str(fail))
 print('PASS: all requested checkers accepted the export.',flush=True)
if __name__=='__main__':main()
