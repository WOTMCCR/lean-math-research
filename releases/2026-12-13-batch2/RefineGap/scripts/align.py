"""Compare all public statement and definition fragments. Optionally check the upstream definitions against source files."""
import hashlib,json,re,sys,tomllib
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def read(m):return (root/(m+'.lean')).read_text()
def chunk(m,start,end):
    text=read(m)
    return text[text.index(start):text.index(end)].rstrip()
domain=read('HDomain').rstrip()+'\n\n'+read('WDomain').split('public section\n',1)[1].lstrip()
challenge=read('Challenge')
solution=read('Solution')
cfg=json.loads((root/'comparator.json').read_text())
ns='RefineGap'
assert challenge[:challenge.index('namespace '+ns)]==domain.rstrip()+'\n\n'
print('PASS: the independent definitions in Challenge and the HDomain and WDomain definition sections are byte-aligned.')
assert all(m.startswith('Mathlib.') for m in re.findall(r'(?m)^public import (\S+)',challenge))
print('PASS Domain bytes and SHA-256',len(domain.encode()),hashlib.sha256(domain.encode()).hexdigest())
assert not cfg['definition_names'] and 'external_kernels' not in cfg
assert len(set(cfg['theorem_names']))==len(cfg['theorem_names'])==6
assert set(cfg['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
def statements(text):
    return {m[1]:m[0] for m in re.finditer(r'(?ms)^theorem (\w+).*? :=(?=(?: by)?\n  [^ ])',text)}
cs,ss=statements(challenge),statements(solution)
assert cs==ss and {ns+'.'+s for s in cs}==set(cfg['theorem_names'])
assert challenge[challenge.index('namespace '+ns):challenge.index('theorem coding')] == \
       solution[solution.index('namespace '+ns):solution.index('theorem coding')]
for name,decl in cs.items():
    print('PASS identical full statement:',name,hashlib.sha256(decl.encode()).hexdigest())
modules={p.stem for p in root.glob('*.lean')}
assert {m['name'] for m in tomllib.loads((root/'lakefile.toml').read_text())['lean_lib']}==modules
for p in sorted(root.glob('*.lean')):
    text=p.read_text()
    assert re.search(r'(?m)^module$',text)
    assert len(text.splitlines())<=10000
    if p.name!='Challenge.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|sorryAx)\b',text),p.name
        assert 'import Challenge' not in text,p.name
assert len(re.findall(r'\bsorry\b',challenge))==6
print('PASS:',len(modules),'modules, six theorem holes only in Challenge.lean, no definition holes. Token check is not a substitute for the kernel.')
if len(sys.argv)==1:
    print('Optional upstream source comparison omitted. See README for the three files.')
    raise SystemExit(0)
base=Path(sys.argv[1])
sources = {
    'Domination.lean': ('280c9718798d667f2e08836455f16e61821f2002b17a84c8d5f4f58020c53b34',
                        [('IsKDominating',124,125),('Decidable',127,129),('kDominationNumber',132,133)]),
    'Degrees.lean': ('0513b1ca92d4b81334f9ab14d7be8966758a0f87716b275cdad31b95d093c01f',[('degreeMultiset',43,44)]),
    'AnnihilationNumber.lean': ('a15dd8645d5bffab9bc921dec0dfec1fbc4048dc40fdb10deed65f8d52b9bd2f',[('annihilationNumber',31,38)]),
}
print('Formal Conjectures source revision 8d74a57aadafa82413b97f04af34c2b363427eef')
for file,(digest,definitions) in sources.items():
    b = (base / file).read_bytes()
    assert hashlib.sha256(b).hexdigest() == digest
    print(file, digest)
    t = b.decode()
    for name,a,z in definitions:
        original = '\n'.join(t.splitlines()[a-1:z])
        assert name in original and original in domain and original in challenge
        print('PASS: exact source including body:', name, 'lines', a, 'through', z)
