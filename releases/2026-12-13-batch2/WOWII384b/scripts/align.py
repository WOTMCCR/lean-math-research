"""Read-only audit for the definitions. Optional argument: directory with upstream source files."""
import hashlib, json, pathlib, re, sys
root=pathlib.Path(__file__).resolve().parents[1]
domain=(root/'TriangleDomain.lean').read_text()
challenge=(root/'Challenge.lean').read_text()
solution=(root/'Solution.lean').read_text()
config=json.loads((root/'comparator.json').read_text())
assert challenge.startswith(domain.rstrip()+'\n')
assert not config['definition_names']
assert len(config['theorem_names'])==5
assert set(config['permitted_axioms']) == {'propext','Quot.sound','Classical.choice'}
assert len(set(config['theorem_names']))==5
def statements(text):
    return {m[1]:m[2] for m in re.finditer(r'(?ms)^theorem (\w+)(.*? :=\n)  [^ ]',text)}
cs,ss=statements(challenge),statements(solution)
assert cs==ss and set(cs)=={s.rsplit('.',1)[1] for s in config['theorem_names']}
for w in ['sorry','admit','axiom','native_decide','implemented_by','unsafe','sorryAx']:
    for path in sorted(root.glob('*.lean')):
        if path.name!='Challenge.lean':
            assert not re.search(r'\b'+w+r'\b',path.read_text()), (w,path.name)
assert len(re.findall(r'\bsorry\b',challenge))==5
print('PASS: three definitions identical in Challenge and Solution sources; no definition holes.')
print('PASS: all five theorem headers equal; five placeholders only in Challenge.lean.')
print('PASS: elementary token scan, not a substitute for axiom audit or kernel replay.')
if len(sys.argv)==1:
    print('Upstream source-byte audit not requested. See README for the pin.')
    raise SystemExit(0)
base=pathlib.Path(sys.argv[1])
sources={'Domination.lean':'280c9718798d667f2e08836455f16e61821f2002b17a84c8d5f4f58020c53b34',
         'Degrees.lean':'0513b1ca92d4b81334f9ab14d7be8966758a0f87716b275cdad31b95d093c01f',
         'GraphConjecture384b.lean':'a29775464c5aad3cce7d172b0371732e774a03ce193981a841b08bb53b20c8f1'}
print('Formal Conjectures source pin 8d74a57aadafa82413b97f04af34c2b363427eef')
for file,h in sources.items():
    b=(base/file).read_bytes()
    assert hashlib.sha256(b).hexdigest()==h
    print(file,h)
    if file.startswith('GraphConjecture'):
        assert '2 < Fintype.card α' in b.decode() and 'h : G.Connected' in b.decode()
        assert 'let T := Finset.univ.image (numTrianglesAtVertex G)' in b.decode()
        conclusion='(G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋'
        assert conclusion in b.decode() and conclusion.replace('card α','card V') in challenge
        print('PASS: the same image and floor inequality; extra spectrum hypothesis, no connectivity/order needed.')
    else:
        for name in (['IsKDominating','kDominationNumber'] if file.startswith('Domination') else ['numTrianglesAtVertex']):
            pat=r'(?m)^(?:noncomputable )?def '+name+r' [^\n]+\n  [^\n]+'
            exact=re.search(pat,b.decode())[0]
            assert exact in domain and exact in challenge
            print('PASS: copied definition including body:',name)
