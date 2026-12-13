from pathlib import Path
import hashlib,sys,re
this=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
if sys.argv[1]=='--audit':
    log=Path(sys.argv[2])
    expected={'Eisenstein':86,'Original':9}[log.stem]
    lines=log.read_text().splitlines()
    assert len(lines)==expected,(log,len(lines))
    for line in lines:
        m=re.fullmatch(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]",line)
        assert m and set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'},line
    print(log.stem,expected,'checks: only standard Lean axioms')
    raise SystemExit
mathlib,root=map(Path,sys.argv[1:])
for line in (this/'SHA256SUMS').read_text().splitlines():
    h,name=line.split('  ',1)
    assert sha(this/name)==h,name
for name in ['lean-toolchain','lake-manifest.json']:
    assert sha(mathlib/name)==sha(this/'lock'/name),name
up=root/'LeanPlayground/PerfectCuboid/LatticeBox.lean'
assert sha(up)=='23695a724b7c65b1528c0fd789396b9fdaf4ac9e35f473374514653b89d93c57',up
for name in ('Eisenstein','Original'):
    s=(this/(name+'.lean')).read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|ofReduceBool|implemented_by|unsafe|run_tac|run_cmd|elab)\b',s),name
print('PASS: checksums, lockfiles, untouched upstream file, source scan')
