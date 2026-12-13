#!/usr/bin/env python3
"""Build the transitive Lean import closure directly, without binary plugins."""
import os,sys,pathlib,re,time,subprocess,concurrent.futures as cf,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
T=Path(os.environ['MATVEEV']).resolve()
B=root/'out'/'build'
L=root/'out'/'logs'
B.mkdir(exist_ok=True,parents=True)
L.mkdir(exist_ok=True,parents=True)
M=Path(os.environ['MATHLIB']).resolve()
os.environ.pop('LEAN_PATH',None)
basepath=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=M,text=True).strip()
os.environ['LEAN_PATH']=str(B)+':'+basepath
rules={}
def src(m): return T/(m.replace('.','/')+'.lean')
def out(m): return B/(m.replace('.','/')+'.olean')
def add(m):
 if m in rules:return
 content=src(m).read_text()
 deps=list(dict.fromkeys(re.findall(r'^import (Matveev(?:\.[\w]+)*)\s*$',content,re.M)))
 rules[m]=deps
 for n in deps:add(n)
for m in sys.argv[1:] or ['Matveev.Statement','Matveev.Liouville','Matveev.HeightArith']: add(m)
def build(m):
 path=out(m)
 path.parent.mkdir(exist_ok=True,parents=True)
 begin=time.time()
 log=L/(m+'.log')
 cmd=['lean','-j2','-Dpp.unicode.fun=true','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-o',str(path),str(src(m).relative_to(T))]
 if path.exists() and path.stat().st_mtime>max(x.stat().st_mtime for x in [src(m)]+list(map(out,rules[m]))) and log.exists() and 'error:' not in log.read_text():return 'cache'
 with log.open('w') as f:
  rc=subprocess.call(cmd,cwd=T,stdout=f,stderr=subprocess.STDOUT)
 if rc:raise Exception(m+' failure '+str(rc)+'\n'+log.read_text()[-1800:])
 return '%.1fs'%(time.time()-begin)
todo=set(rules)
done=set()
queue={}
start=time.time()
failures=[]
print('closure',len(todo),flush=True)
N=int(os.getenv('JOBS','3'))
with cf.ThreadPoolExecutor(max_workers=N) as ex:
 while todo or queue:
  ready=sorted(x for x in todo if set(rules[x])<=done)
  for m in ready[:max(0,N-len(queue))]:
   todo.remove(m)
   queue[ex.submit(build,m)]=m
  if not queue: break
  completed,_=cf.wait(queue,return_when=cf.FIRST_COMPLETED)
  for f in completed:
   m=queue.pop(f)
   try:
    status=f.result()
    done.add(m)
    print('[%d/%d]'%(len(done),len(rules)),m,status,'total %.1fs'%(time.time()-start),flush=True)
   except Exception as e:
    failures.append(m);print(str(e),flush=True)
print('done',len(done),'failed',failures,'blocked',len(todo),flush=True)
sys.exit(int(bool(failures or todo)))
