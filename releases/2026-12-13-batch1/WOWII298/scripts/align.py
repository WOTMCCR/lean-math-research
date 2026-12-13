"""Offline exact-source audit. Optional argument: directory with the four upstream .lean files."""
import hashlib, json, re, sys
from pathlib import Path
root = Path(__file__).resolve().parents[1]
domain = (root / 'TotalDomain.lean').read_text()
challenge = (root / 'Challenge.lean').read_text()
solution = (root / 'Solution.lean').read_text()
cfg = json.loads((root / 'comparator.json').read_text())
ns = 'WrittenOnTheWallII.GraphConjecture298'
assert challenge.startswith(domain.rstrip() + '\n')
assert all(m.startswith('Mathlib.') for m in re.findall(r'(?m)^public import (\S+)',challenge))
assert not cfg['definition_names']
assert len(set(cfg['theorem_names'])) == len(cfg['theorem_names']) == 4
assert set(cfg['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
def statements(text):
    return {m[1]:m[0] for m in re.finditer(r'(?ms)^theorem (\w+).*? :=(?=\n  [^ ])',text)}
cs,ss = statements(challenge), statements(solution)
assert cs == ss and {ns + '.' + s for s in cs} == set(cfg['theorem_names'])
assert challenge[challenge.index('namespace '+ns):challenge.index('theorem conjecture298')] == \
       solution[solution.index('namespace '+ns):solution.index('theorem conjecture298')]
for path in sorted(root.glob('*.lean')):
    if path.name != 'Challenge.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|sorryAx)\b',path.read_text()), path.name
assert len(re.findall(r'\bsorry\b',challenge)) == 4
print('PASS: all graph definitions identical between Challenge source and the imported TotalDomain; no definition holes.')
print('PASS: four identical declaration headers; four placeholders only in Challenge.lean.')
print('PASS: simple token screen, not a substitute for kernel or axiom audit.')
if len(sys.argv) == 1:
    print('No upstream directory requested. See README for the source pin.')
    raise SystemExit(0)
base = Path(sys.argv[1])
sources = {
    'Domination.lean': ('280c9718798d667f2e08836455f16e61821f2002b17a84c8d5f4f58020c53b34',
                        [('IsTotalDominating',82,83),('IsTotalNDominatingSet',86,89),('totalDominationNumber',92,93)]),
    'Degrees.lean': ('0513b1ca92d4b81334f9ab14d7be8966758a0f87716b275cdad31b95d093c01f',[('degreeMultiset',43,44)]),
    'AnnihilationNumber.lean': ('a15dd8645d5bffab9bc921dec0dfec1fbc4048dc40fdb10deed65f8d52b9bd2f',[('annihilationNumber',31,38)]),
    'GraphConjecture298.lean': ('e0d956bcdee955087c43856f452e4b93c7b42189ffc500dfd69fe131c94a1c9e',[])}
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
    if file.startswith('GraphConjecture'):
        decl = t[t.index('namespace ' + ns):t.index(' := by\n  sorry')+3]
        adapted = decl.replace('@[category research open, AMS 5]\n','')
        assert adapted in solution and adapted in challenge
        print('PASS: source namespace, binders, local scope, hypotheses, all six inequalities of vertices, four adjacency tests, and full conclusion. Only the catalogue attribute removed from this block.')
        print('SHA256 of corresponding plain declaration:', hashlib.sha256(cs['conjecture298'].encode()).hexdigest())
