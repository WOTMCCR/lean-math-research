from pathlib import Path
import hashlib,sys,re
cert=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def scan(p):
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|ofReduceBool|implemented_by|unsafe|run_tac|run_cmd|elab)\b',p.read_text()),p
if sys.argv[1]=='--audit':
    log=Path(sys.argv[2])
    expected={'Sparse':20,'TwoRoot':8,'Boundary':1,'Mobius':2,'Projective':4,'Answers':3}[log.stem]
    lines=re.sub(r'\n[ \t]+',' ',log.read_text()).strip().splitlines()
    assert len(lines)==expected,(log,len(lines))
    for line in lines:
        m=re.fullmatch(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]",line)
        assert m and set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'},line
    ref=cert/'logs'/log.name
    assert sorted(lines)==sorted(re.sub(r'\n[ \t]+',' ',ref.read_text()).strip().splitlines())
    print(log.stem,expected,'checks: only standard Lean axioms')
    raise SystemExit
if sys.argv[1]=='--prepared':
    out=Path(sys.argv[2])
    for raw in (cert/'prepared.sha256').read_text().splitlines():
        h,f=raw.split('  ',1)
        assert sha(out/f)==h,f
        scan(out/f)
    print('PASS: transformed files and upstream-facing proof')
    raise SystemExit
mathlib,root=map(Path,sys.argv[1:])
for line in (cert/'SHA256SUMS').read_text().splitlines():
    h,name=line.split('  ',1)
    assert sha(cert/name)==h,name
for name in ['lean-toolchain','lake-manifest.json']:
    assert sha(mathlib/name)==sha(cert/'lock'/name),name
for raw in (cert/'upstream.sha256').read_text().splitlines():
    h,f=raw.split('  ',1)
    assert sha(root/'LeanPlayground/PerfectCuboid'/f)==h,f
for p in cert.glob('*.lean'):scan(p)
print('PASS: checksums, lockfiles, ten upstream files, source scan')
