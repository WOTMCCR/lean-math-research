"""Offline replay against mathlib dependencies on LEAN_PATH. No remote writes, installation or network requests."""
import argparse,datetime,hashlib,json,os,pathlib,re,shlex,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parents[1]
os.chdir(root)
a=argparse.ArgumentParser(description=__doc__)
a.add_argument('--out',help='new output directory for objects and exports')
a.add_argument('--fresh',action='store_true',help='also replay the entire imported environment, several minutes')
a.add_argument('--comparator',action='store_true',help='run Lake Comparator on generated exports in its standard sandbox')
args=a.parse_args()
if args.out:
    work=Path(args.out).resolve()
    work.mkdir(parents=True)
else:
    work=Path(tempfile.mkdtemp(prefix='total-check-'))
def log(*msg):print(*msg,flush=True)
def now():log(datetime.datetime.now(datetime.timezone.utc).isoformat())
now()
cfg=json.loads((root/'comparator.json').read_text())
assert cfg['definition_names']==[] and 'external_kernels' not in cfg
allow=cfg['permitted_axioms']
assert set(allow)=={'Quot.sound','propext','Classical.choice'}
prefix=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
def cmd(tool,*params,capture=False,check=True):
    ar=[str(tool),*map(str,params)]
    log('+',shlex.join(ar).replace(str(work),'$WORK').replace(str(root),'$PROJECT'))
    r=subprocess.run(ar,stdout=subprocess.PIPE if capture else None,stderr=subprocess.STDOUT,text=True)
    log('exit',r.returncode)
    if capture:log(r.stdout.replace(str(work),'$WORK').replace(str(root),'$PROJECT').rstrip())
    if check:r.check_returncode()
    return r
def digest(file):
    with open(file,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
v=cmd('lean','--version',capture=True).stdout
assert '4.35.0-rc2' in v
assert os.environ.get('LEAN_PATH'),'Run using lake env python3 or set the pinned dependencies on LEAN_PATH.'
for p in sorted([*root.glob('*.lean'),root/'lakefile.toml',root/'lake-manifest.json',root/'lean-toolchain',root/'comparator.json']):
    log(digest(p),p.name)
cmd('python3','scripts/align.py')
os.environ['LEAN_NUM_THREADS']='2'
os.environ['LEAN_PATH']=str(work)+os.pathsep+os.environ['LEAN_PATH']
mods='CoverBasics CoverPairs MixedCover TotalDomain GraphTools Supports Weighted Frontiers Boundary LowCut Cutoff Sharp CactusDefs Local RingTools Branches RootGrowth Gluing BinaryPatterns RingPatterns Pruning CycleBudget StepCounts Compression Expansion Spines TreeEnd Classification CactusEdges CactusBridge ForestDual TreeCode CactusForms Paint FreeRings ThetaDefs ThetaGeometry ThetaDegrees ThetaCycles ThetaPaint ThetaIsolation ThetaUpper ThetaWords ThetaEar ThetaDichotomy AllGraphs MarkedStats CactusStats DegreeShape DegreeConsequences AddVertex DegreeTallies DegreeBags TipGraft GraftProjection GraftNormal HostTree StemPair Blossom GraftGrowth BareRealization ChordRealization ProfileIff RankSpectrum Solution Axioms Challenge'.split()
assert set(mods)=={p.stem for p in root.glob('*.lean')}
for m in mods:
    out=cmd('lean','-j2','--root',root,'-DautoImplicit=false','-DrelaxedAutoImplicit=false',
            '-DwarningAsError='+('false' if m=='Challenge' else 'true'),'-o',work/(m+'.olean'),m+'.lean',capture=True)
    if m=='Axioms':
        audits=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out.stdout)
        assert len(audits)==52 and set(cfg['theorem_names'])<={n for n,_ in audits}
        assert all(set(val.strip() for val in ax.split(','))==set(allow) for _,ax in audits)
        log('PASS: 52 axiom audits, exactly the allowed three in each.')
if args.fresh:cmd('leanchecker','-v','--fresh','Solution');now()
# Exact declaration vector of Lake/CLI/Check.lean, compareIt in this pinned Lean release.
prim='Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'.split()
targets=['Quot','Quot.mk','Quot.lift','Quot.ind',*cfg['theorem_names'],*allow,*prim]
for name in ['Challenge','Solution']:
    path=work/(name+'.ndjson')
    call=['leanexport',name,'--',*targets]
    log('+',shlex.join(call),'>',path.name)
    with open(path,'wb') as fout:subprocess.run(call,stdout=fout,check=True)
    log(path.stat().st_size,digest(path),path.name)
solution=work/'Solution.ndjson'
kcfg=work/'nanoda.json'
kcfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(solution),permitted_axioms=allow,unpermitted_axiom_hard_error=True,
                               num_threads=4,nat_extension=True,string_extension=True)))
log('Direct checker runs below are distinct from the subsequent sandboxed Lake command.')
cmd('leanchecker','--from-export',solution)
cmd('con-ron',solution)
cmd('nanoda_bin',kcfg)
log('PASS: direct Lean default, con-ron and NanoDa checks.')
now()
if args.comparator:
    local=work/'local-comparator.json'
    cfg.pop('enable_nanoda',None)
    cfg['external_kernels']={k:[str(prefix/'bin'/b)] for k,b in [('nanoda','nanoda_bin'),('con-ron','con-ron')]}
    local.write_text(json.dumps(cfg,indent=2)+'\n')
    r=cmd('lake','comparator','--config',local,'--challenge-from-export',work/'Challenge.ndjson',
         '--solution-from-export',solution,capture=True,check=False)
    log('Sandboxed export-mode Comparator exit code:',r.returncode)
    now()
    sys.exit(r.returncode)
log('Comparator not requested. This is not a full Palomar preflight.')
