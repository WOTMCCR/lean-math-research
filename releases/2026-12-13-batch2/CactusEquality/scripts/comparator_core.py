"""Call the two public static checks from the pinned Lake library, without importing either proof module.
Unlike lake comparator, this does not perform a sandboxed build or run the external checkers.
"""
from pathlib import Path
import sys,hashlib,json,subprocess,tempfile,datetime,os
root=Path(__file__).resolve().parents[1]
work=Path(sys.argv[1]).resolve()
config=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else root/'comparator.json'
cfg=json.loads(config.read_text())
assert not cfg['definition_names']
assert set(cfg['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
prim='Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'.split()
code="""module
import Lake.Check.Compare
import Lake.Check.Axioms
import Lean

open Lake.Check

public def main (args : List String) : IO Unit := do
  let c :: s :: rest := args | throw (IO.userError "supply both exports and target list")
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk c .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk s .read)
  let names := (rest.take N_THEOREMS).toArray.map String.toName
  let legal := ((rest.drop N_THEOREMS).take 3).toArray.map String.toName
  let prims := (rest.drop (N_THEOREMS + 3)).toArray.map String.toName
  IO.ofExcept <| compareAt challenge solution (names ++ legal) #[] prims
  IO.println "PASS Lake.Check.compareAt: exported theorem targets and transitive statement constants."
  IO.ofExcept <| checkAxioms solution names #[] legal
  IO.println "PASS Lake.Check.checkAxioms: exported proof dependencies under the configured whitelist."
""".replace('N_THEOREMS',str(len(cfg['theorem_names'])))
print(datetime.datetime.now(datetime.timezone.utc).isoformat(),flush=True)
print('Static checks only. Not an isolated end-to-end result.',flush=True)
print('Targets:',*cfg['theorem_names'],flush=True)
print('Legal axioms:',*cfg['permitted_axioms'],flush=True)
print('Primitive targets:',*prim,flush=True)
inputs=[work/name for name in ['Challenge.ndjson','Solution.ndjson']]
for f in inputs:
 with open(f,'rb') as data:print(f.name,hashlib.file_digest(data,'sha256').hexdigest(),flush=True)
with tempfile.TemporaryDirectory(prefix='lake-core-') as d:
 p=Path(d)/'Inspect.lean'
 p.write_text(code)
 env=os.environ.copy()
 env.pop('LEAN_PATH',None)
 prefix=Path(subprocess.check_output(['lean','--print-prefix'],text=True,env=env).strip())
 lib=prefix/'lib'/'lean'/'libLake_shared.so'
 with open(lib,'rb') as f:print('libLake_shared.so',hashlib.file_digest(f,'sha256').hexdigest(),flush=True)
 cmd=['lean','--load-dynlib='+str(lib),'--run',str(p),*map(str,inputs),*cfg['theorem_names'],*cfg['permitted_axioms'],*prim]
 result=subprocess.run(cmd,cwd=d,env=env)
 print('exit',result.returncode,flush=True)
 result.check_returncode()
print(datetime.datetime.now(datetime.timezone.utc).isoformat())
